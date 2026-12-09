#!/usr/bin/env python3
"""Search literal rewrite calculi and compute their intrinsic Pareto frontier."""
import argparse
import csv
from collections import defaultdict
import io
from pathlib import Path
import sys
import tempfile
import zipfile

from search_calculi import dominates, format_table, write_result


def new_tables(max_rules, wanted=None):
    from calculus_smt import synthesize
    from calculus_core import layouts, dispatch, entries, direct_table, factored_table
    from calculus_check import check
    from erasure import read_table

    for layout in layouts():
        if wanted and not any(wanted.startswith(f'shared{n}-{layout.name}-') for n in (7, 9)):
            continue
        for law, p, q, forward, order in synthesize(layout, max_rules):
            name = f'shared{7 if forward else 9}-{layout.name}-{law.name}-{order}'
            if wanted and wanted != name:
                continue
            bodies = dispatch(layout, law, p, q)
            table = (factored_table if forward else direct_table)(layout, bodies, order)
            rules = entries(table)
            check(layout, law, read_table(rules), bodies, rules)
            yield name, table


def prior_tables(root, project, max_rules=None, wanted=None):
    from calculus_catalog import historical_tables, old_catalog

    with (project / 'frontier.csv').open() as file:
        ids = [row['id'] for row in csv.DictReader(file)
               if (max_rules is None or int(row['rules']) <= max_rules)
               and (not wanted or row['id'] == wanted)]
    yield from old_catalog(root, ids)
    if not wanted or wanted.startswith(('archive/', 'lateral/')):
        for name, table in historical_tables(root, project):
            if not wanted or wanted == name:
                yield name, table


def search(root, project, args):
    from itertools import chain
    from calculus_core import entries
    from calculus_catalog import canonical_table, measure
    from historical import efficient

    rows = {}
    aliases = defaultdict(list)
    new = new_tables(args.max_rules, args.export)
    old = () if args.new_only else prior_tables(root, project, args.max_rules, args.export)
    for name, table in chain(new, old):
        metrics = measure(table)
        if metrics['rules'] > args.max_rules or (args.max_rhs is not None and metrics['max_rhs'] > args.max_rhs):
            continue
        if args.export:
            return format_table(dict(rules=entries(table)))
        rows[name] = metrics
        aliases[canonical_table(table)].append(name)
    if args.export:
        raise ValueError('Unknown calculus or outside requested bounds: ' + args.export)
    target = rows.get(args.improve_on)
    if args.improve_on and target is None:
        # The reference may predate the grammar or exceed the new clause/RHS budget.
        candidates = chain(new_tables(9, args.improve_on), prior_tables(root, project, wanted=args.improve_on))
        ref = next(candidates, None)
        if ref is None:
            raise ValueError('Unknown reference calculus: ' + args.improve_on)
        target = measure(ref[1])
    labels = {}
    for names in aliases.values():
        names.sort()
        rep = names[0]
        if any(rows[name] != rows[rep] for name in names):
            raise ValueError(f'Inconsistent metrics for identical literal tables: {names}')
        labels[rep] = names[1:]
    winners = efficient({name: tuple(rows[name].values()) for name in labels})
    buf = io.StringIO()
    fields = ['roles', 'rules', 'test_nodes', 'worst_tests', 'depth', 'max_lhs', 'max_rhs', 'total_literals']
    writer = csv.DictWriter(buf, ['id', 'aliases', 'pareto', *fields], lineterminator='\n')
    writer.writeheader()
    pool = labels if (args.all or args.min_total) else winners
    listed = [name for name in sorted(pool) if target is None or dominates(rows[name], target)]
    if args.min_total and listed:
        minimum = min(rows[name]['total_literals'] for name in listed)
        listed = [name for name in listed if rows[name]['total_literals'] == minimum]
        print(f'Minimum expanded total in this search: {minimum}', file=sys.stderr)
    for name in listed:
        writer.writerow(dict(id=name, aliases=' '.join(labels[name]), pareto=int(name in winners), **rows[name]))
    print(f'{len(rows)} feasible labels, {len(labels)} distinct literal tables, '
          f'{len(winners)} nondominated tables, '
          f'{len({tuple(rows[n].values()) for n in winners})} distinct frontier vectors; '
          f'{len(listed)} tables listed', file=sys.stderr)
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-rules', type=int, default=15, help='primitive clause budget')
    parser.add_argument('--max-rhs', type=int, help='literal RHS budget on expanded tables')
    parser.add_argument('--new-only', action='store_true', help='restrict to the shared-dispatch grammar')
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--min-total', action='store_true',
                           help='all ties at the minimum total literal count, including dominated ties')
    selection.add_argument('--all', action='store_true', help='include dominated tables')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--improve-on', metavar='ID', help='only list strict structural improvements over ID')
    mode.add_argument('--export', metavar='ID', help='emit one expanded table as JSON')
    parser.add_argument('--output', type=Path, help='default stdout')
    args = parser.parse_args()
    if args.export and args.min_total:
        parser.error('--min-total lists every minimum tie; use --export separately for a listed ID')
    if args.max_rules < 0 or (args.max_rhs is not None and args.max_rhs < 0):
        parser.error('size bounds must be nonnegative')
    project = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='tree-structure-') as tmp:
        root = Path(tmp)
        with zipfile.ZipFile(project / 'automated_tree_calculus_research.zip') as release:
            release.extractall(root)
        sys.path[:0] = [str(project / 'synthesis'), str(root / 'research'), str(root)]
        write_result(args.output, search(root, project, args))


if __name__ == '__main__':
    main()
