"""Intrinsic table measurements and previously published comparison tables."""
from itertools import permutations
import json
import zipfile

import distribution as d
from calculus_core import L


def pattern(pattern_term, path, tests):
    if pattern_term[0] == 'V':
        return
    head, children = d.rw.spine(pattern_term)
    d.rw.require(head == L and len(children) <= 2, 'Expected native constructor pattern')
    tests[path] = len(children)
    for i, child in enumerate(children):
        pattern(child, (*path, i), tests)


def decision_tree(rows):
    """Minimum worst depth of a sequential native L/S/F classifier."""
    if len(rows) == 1 and not rows[0]:
        return 0, 0
    depths = []
    for path in set.intersection(*(set(row) for row in rows)):
        if len(path) > 1 and path[:-1] in rows[0]:
            continue
        groups = [[{p: tag for p, tag in row.items() if p != path}
                   for row in rows if row[path] == arity] for arity in range(3)]
        if all(groups):
            children = [decision_tree(group) for group in groups]
            depths.append((1 + max(h for h, _ in children), 1 + sum(n for _, n in children)))
    if not depths:
        raise ValueError('Patterns do not form a complete sequential native partition')
    return min(depths)


def measure(table):
    rows = []
    for _, lhs, rhs in table:
        vars_lhs = d.rw.parameters(lhs)
        d.rw.require(vars_lhs == d.rw.parameters(rhs) and all(v == 1 for v in vars_lhs.values()),
                     'Rule must transfer every parameter once')
        head, fields = d.rw.spine(lhs)
        d.rw.require(head == L and len(fields) == 3, 'Expected saturated Delta')
        row = {}
        for i, field in enumerate(fields):
            pattern(field, (i,), row)
        rows.append(row)
    worst, nodes = decision_tree(rows)
    lhs_sizes = [d.literals(lhs) for _, lhs, _ in table]
    rhs_sizes = [d.literals(rhs) for _, _, rhs in table]
    return dict(roles=len({name.split('.')[0] for name, _, _ in table}),
                rules=len(table), test_nodes=nodes, worst_tests=worst,
                depth=max(d.depth(lhs) for _, lhs, _ in table),
                max_lhs=max(lhs_sizes), max_rhs=max(rhs_sizes),
                total_literals=sum(lhs_sizes) + sum(rhs_sizes))


def canonical_table(table):
    """Ignore names and clause order, retain every literal position and variable transfer."""
    rules = []
    for _, lhs, rhs in table:
        names = {}
        def encode(term):
            if term[0] == 'V':
                return ('V', names.setdefault(term[1], len(names)))
            if term[0] == 'A':
                return ('A', encode(term[1]), encode(term[2]))
            return term
        rules.append((encode(lhs), encode(rhs)))
    return tuple(sorted(rules))


def decoded(records):
    return [(row['name'], d.rw.from_json(row['lhs']), d.rw.from_json(row['rhs'])) for row in records]


def old_catalog(root, ids):
    """Rebuild each specialized table from its induction source and its identifier."""
    from itertools import groupby
    for parent, names in groupby(sorted(ids), key=lambda name: name.split('+')[0]):
        system, proof = d.load_parent(root, parent)
        tiles = {(role, word): d.specialize(system, role, induction, word, pat)
                 for role, induction in [('K', d.erasure(system)), ('G', proof)]
                 for word, pat in d.patterns(3)}
        for name in names:
            split = set(name.split('+')[1:])
            selected = []
            def walk(role, word):
                key = ('K.' if role == 'K' else '') + word
                if key in split:
                    for tag in 'LSF':
                        walk(role, word + tag)
                else:
                    selected.append(tiles[role, word])
            for role in ('K', 'G'):
                for tag in 'LSF':
                    walk(role, tag)
            yield name, decoded(d.rule_table(system, selected)['rules'])


def historical_tables(root, project):
    from auto_constant_benchmarks import ConstantBasis, tree_json
    from auto_tied_benchmarks import Basis
    from auto_law37_benchmarks import LawBasis, representatives
    from auto_partition_payload_benchmarks import PayloadLawBasis
    import cost_native_nine_dispatch as nine

    def data(stem):
        return json.loads((root / 'research' / (stem + '.json')).read_text())

    def convert(rules):
        return [(name, d.rw.from_json(tree_json(lhs)), d.rw.from_json(tree_json(rhs)))
                for name, lhs, rhs in rules]

    def orders(prefix, group, factory, args):
        for order in permutations(range(3)):
            name = f'archive/{prefix}{group:02d}_q' + ''.join(map(str, order))
            yield name, convert(factory(*args, order).rules)

    for group, cert in enumerate(data('auto_partition_results')['frontier']):
        yield from orders('e', group, Basis, (cert,))
    for stem, prefix, basis in [('auto_algebra_all_laws_results', 'g', LawBasis),
                                ('auto_partition_payload_laws_results', 'p', PayloadLawBasis)]:
        for group, cert, _ in representatives(data(stem)['frontier']):
            yield from orders(prefix, group, basis, (cert,))
    bundle = data('auto_algebra_one_constant_adapters_certificates')
    certs = {item['group']: cert for item, cert in zip(bundle['table_groups'], bundle['certificates'], strict=True)}
    for row in data('auto_algebra_one_constant_adapters_results')['results']:
        group = row['group']
        yield from orders('c', group, ConstantBasis, (row, certs[group]))
    table = []
    for lhs in nine.witnesses():
        step = nine.root_step(lhs)
        table.append((step.rule, lhs, step.result))
    yield 'archive/nine-Q-dispatch', convert(table)
    with zipfile.ZipFile(project / 'lateral_tree_calculus_research.zip') as lateral:
        for name in ('architecture_strict21', 'architecture_strict22', 'arity34', 'arity20', 'arity20_env'):
            rules = json.loads(lateral.read(f'research/lateral_{name}_rules.json'))['rules']
            yield 'lateral/' + name, decoded(rules)
