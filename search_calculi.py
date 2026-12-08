#!/usr/bin/env python3
"""Search distributor rules, print a Pareto catalog, or materialize and run one option."""
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import argparse
import csv
import io
import json
from pathlib import Path
import sys
import tempfile
import zipfile


def arguments():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--base', action='append', help='kernel name (repeatable, default all designs)')
    p.add_argument('--prefix', type=int, default=3, help='maximum native constructors inspected')
    p.add_argument('--max-rules', type=int, default=15)
    p.add_argument('--max-rhs', type=int, help='maximum literal RHS of any primitive')
    p.add_argument('--copy-bound', nargs=2, metavar=('SHAPE', 'STEPS'),
                   help='SMT constraint on literal copying for one named input')
    p.add_argument('--measure', action='store_true',
                   help='include the full heap suite and a joint Pareto flag in the catalog')
    p.add_argument('--improve-on', metavar='ID',
                   help='only list strict Pareto improvements over this feasible option')
    p.add_argument('--jobs', type=int, default=1, help='number of parents to measure concurrently')
    p.add_argument('--output', type=Path, help='catalog CSV (default stdout)')
    modes = p.add_mutually_exclusive_group()
    modes.add_argument('--export', metavar='ID', help='emit one expanded rule table as JSON')
    modes.add_argument('--bench', metavar='ID', help='execute one option on the release heap')
    modes.add_argument('--compare-archive', type=Path, metavar='CATALOG',
                       help='combine a catalog CSV with the archived 13/47-coordinate study')
    modes.add_argument('--run', metavar='ID', help='evaluate a closed term using one option')
    p.add_argument('--term', type=Path, help='closed literal JSON input for --run')
    p.add_argument('--schedule', choices=('fifo', 'lifo'), default='fifo')
    p.add_argument('--limit', type=int, default=1000000, help='maximum contractions for --run')
    args = p.parse_args()
    if args.prefix < 1 or args.max_rules < 0 or (args.max_rhs is not None and args.max_rhs < 0):
        p.error('prefix must be positive and size bounds nonnegative')
    if args.jobs < 1 or (args.measure and (args.bench or args.export or args.run or args.compare_archive)):
        p.error('--jobs must be positive; --measure generates a catalog')
    if bool(args.term) != bool(args.run) or args.limit < 0:
        p.error('--run needs --term and a nonnegative step limit')
    if args.improve_on and (args.run or args.export or args.bench or args.compare_archive):
        p.error('--improve-on applies to catalog searches')
    return args


def identifier(name, selected):
    splits = set()
    for tile in selected:
        prefix = 'K.' if tile.role == 'K' else ''
        splits.update(prefix + tile.word[:i] for i in range(1, len(tile.word)))
    return '+'.join([name, *sorted(splits)])


def dominates(a, b):
    return all(a[k] <= b[k] for k in a) and any(a[k] < b[k] for k in a)


def format_table(table):
    blocks = []
    for rule in table['rules']:
        fields = [f'      "{field}": {json.dumps(rule[field])}' for field in ('name', 'lhs', 'rhs')]
        blocks.append('    {\n' + ',\n'.join(fields) + '\n    }')
    return '{\n  "rules": [\n' + ',\n'.join(blocks) + '\n  ]\n}\n'


def collect(parent, *, root, args):
    import distribution as d
    from selection import selections
    import workloads as work

    shapes = work.inputs()
    bound = None
    if args.copy_bound:
        name, steps = args.copy_bound
        if name not in shapes:
            raise ValueError('Choose an input from ' + ', '.join(shapes))
        bound = shapes[name], int(steps)
    wanted = args.export or args.bench or args.run
    rows, measured = {}, {}
    details = None
    system, proof = d.load_parent(root, parent)
    fixed = d.fixed_rules(system)
    tiles = [d.specialize(system, role, induction, word, pattern)
             for role, induction in [('G', proof), ('K', d.erasure(system))]
             for word, pattern in d.patterns(args.prefix)]
    built, ns = work.programs(system, proof)
    adapters = {a['kind']: a for a in proof['adapters']}
    copy = adapters['copy']
    copier_size = d.rw.size(d.rw.from_json(copy['program']))
    adapter_records = sum(d.literals(system.by_name[s['rule']].rhs)
                          for s in copy['steps'] if s['kind'] == 'primitive')
    fixed_total = sum(d.literals(r.lhs) + d.literals(r.rhs) for r in fixed)
    for selected in selections(tiles, fixed, args.max_rules, args.max_rhs, bound,
                               copy['primitive_contractions']):
        by_role = {role: [t for t in selected if t.role == role] for role in ('G', 'K')}
        for family in by_role.values():
            d.check_cover([t.word for t in family])
        name = identifier(parent, selected)
        if wanted and name != wanted:
            continue
        rules = [*fixed, *selected]
        metrics = dict(rules=len(rules), max_rhs=max(d.literals(r.rhs) for r in rules),
                       max_lhs=max(d.literals(r.lhs) for r in rules),
                       depth=max(d.depth(r.lhs) for r in rules),
                       total_literals=fixed_total + sum(d.literals(t.lhs) + d.literals(t.rhs)
                                                        for t in selected),
                       copy_program=copier_size,
                       subst_program=d.literals(d.rw.from_json(adapters['substitution']['program'])),
                       subst_tail=adapters['substitution']['primitive_contractions'])
        metrics.update({p.lower() + '_program': work.syntax.size(v) for p, v in built.items()})
        for label, tree in shapes.items():
            steps, records = d.case_cost(tree, by_role['G'])
            metrics['erase_' + label], metrics['erase_alloc_' + label] = d.case_cost(tree, by_role['K'])
            metrics['copy_' + label] = copy['primitive_contractions'] + steps
            metrics['subst_' + label] = metrics['subst_tail'] + steps
            metrics['alloc_' + label] = copier_size + 1 + d.rw.size(tree) + adapter_records + records
        if bound and metrics['copy_' + args.copy_bound[0]] > bound[1]:
            raise RuntimeError('SMT cost disagrees with decoded model')
        rows[name] = metrics
        if args.measure:
            result = work.heap_runs(d.rule_table(system, selected), proof, built, ns, metrics)
            measured[name] = work.measured_coordinates(result)
        if wanted:
            table = d.rule_table(system, selected)
            if args.run:
                details = work.run_term(table, json.loads(args.term.read_text()),
                                        args.schedule, args.limit)
            elif args.bench:
                details = work.heap_runs(table, proof, built, ns, metrics)
            else:
                details = table

    return rows, measured, details


def run(root, args):
    from distribution import PARENTS
    wanted = args.export or args.bench or args.run
    parents = list(dict.fromkeys(args.base or ([wanted.split('+')[0]] if wanted else PARENTS)))
    if set(parents) - set(PARENTS):
        raise ValueError('Choose a parent from ' + ', '.join(PARENTS))
    process = partial(collect, root=root, args=args)
    if args.jobs > 1 and len(parents) > 1:
        with ProcessPoolExecutor(max_workers=min(args.jobs, len(parents))) as pool:
            batches = list(pool.map(process, parents))
    else:
        batches = list(map(process, parents))
    rows, measured = {}, {}
    details = None
    for batch, runs, item in batches:
        rows.update(batch)
        measured.update(runs)
        if item is not None:
            details = item

    if wanted:
        if details is None:
            raise ValueError(f'{wanted} is outside this search; check parent, prefix and bounds')
        result = format_table(details) if args.export else json.dumps(details, indent=2) + '\n'
    else:
        buf = io.StringIO()
        fields = list(next(iter(rows.values()))) if rows else []
        measured_fields = list(next(iter(measured.values()))) if measured else []
        flags = ['static_pareto', 'pareto'] if args.measure else ['pareto']
        writer = csv.DictWriter(buf, fieldnames=['id', *flags, *fields, *measured_fields],
                                lineterminator='\n')
        writer.writeheader()
        frontier_size = 0
        joint = {name: metrics | measured.get(name, {}) for name, metrics in rows.items()}
        baseline = None
        if args.improve_on:
            if args.improve_on not in joint:
                raise ValueError('Include the baseline kernel and its rule budget in this search')
            baseline = joint[args.improve_on]
        count = 0
        for name, metrics in sorted(joint.items()):
            if baseline is not None and not dominates(metrics, baseline):
                continue
            pareto = not any(dominates(other, metrics) for other in joint.values())
            flags = {}
            if args.measure:
                flags['static_pareto'] = int(not any(dominates(other, rows[name])
                                                     for other in rows.values()))
            writer.writerow(dict(id=name, **flags, pareto=int(pareto), **metrics))
            frontier_size += pareto
            count += 1
        print(f'{len(rows)} feasible options, {count} listed, {frontier_size} Pareto options listed',
              file=sys.stderr)
        result = buf.getvalue()
    write_result(args.output, result)


def write_result(path, result):
    if path:
        path.write_text(result)
    else:
        sys.stdout.write(result)


def main():
    args = arguments()
    project = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='tree-calculus-') as tmp:
        root = Path(tmp)
        with zipfile.ZipFile(project / 'automated_tree_calculus_research.zip') as release:
            release.extractall(root)
        sys.path[:0] = [str(project / 'synthesis'), str(root / 'research'), str(root)]
        if args.compare_archive:
            from historical import compare
            write_result(args.output, compare(root, args.compare_archive))
        else:
            run(root, args)


if __name__ == '__main__':
    main()
