"""Synthesize primitive rules by specializing literal structural-induction traces."""
from collections import Counter
from dataclasses import dataclass
import json

import auto_induction_law_certificate as checker
import rewrite_certificates as rw
import erasure as orientation

L = rw.DELTA
app = rw.application
BASES = {
    'earlier55': ('auto_induction', 0),
    'selected41': ('auto_induction', 1),
    'selected37': ('auto_induction_law37_selected', 0),
    'balanced37': ('auto_induction_payload37', 0),
    'balanced31': ('auto_induction_payload31', 0),
    'law31': ('auto_induction_law31', 0),
    'law29': ('auto_algebra_law29', 0),
    'law27': ('auto_algebra_law27', 0),
    'law25': ('auto_algebra_law25', 0),
}


PARENTS = tuple(prefix + name for prefix in ('', 'reversed-', 'packed-', 'packed-reversed-')
                for name in BASES)


def literals(term):
    return rw.size(term) - sum(rw.parameters(term).values())


def depth(term):
    return max(len(path) for path, _ in rw.positions(term))


def load_parent(root, name):
    design = name.removeprefix('packed-')
    parent = design.removeprefix('reversed-')
    source, index = BASES[parent]
    path = root / 'research' / (source + '_certificates.json')
    proof = json.loads(path.read_text())['certificates'][index]
    system = rw.RewriteSystem(root / proof['rules_file'])
    if 'law' not in proof:
        import auto_induction_certificate as original
        original.check_certificate(system, proof)
        distributor = rw.from_json(proof['distributor'])
        roles = {key: rw.variable(key) for key in checker.ROLES}
        law = original.body(roles, rw.variable('z'))
        adapter = rw.instantiate(distributor, {
            'a': checker.P, 'c': L, 'b': checker.stem(L), 'd': checker.Q})
        proof = checker.produce_certificate(system, name, proof['rules_file'], law,
                                            adapter, rw.from_json(proof['copy_finish']['program']))
    checker.check_certificate(system, proof)
    if parent != design:
        system, proof = orientation.reverse(system, proof, parent)
    if design != name:
        system, proof = orientation.pack_cases(system, proof)
    for adapter in proof['adapters']:
        rw.require(all(not step.get('rule', '').startswith(('G.', 'K.1', 'K.2'))
                       for step in adapter['steps']),
                   'Adapter invokes a primitive being replaced')
    return system, proof


def patterns(limit):
    """Nonempty preorder prefixes of native values, with fresh independent holes."""
    def descend(word, pattern):
        for path, node in rw.positions(pattern):
            if node[0] == 'V':
                break
        else:
            return
        for tag, arity in zip('LSF', range(3)):
            children = [rw.variable(f'h{len(word)}_{i}') for i in range(arity)]
            tree = rw.replace(pattern, path, app(L, *children))
            yield word + tag, tree
            if len(word) + 1 < limit:
                yield from descend(word + tag, tree)
    yield from descend('', rw.variable('root'))


@dataclass(frozen=True)
class Tile:
    role: str
    word: str
    pattern: tuple
    lhs: tuple
    rhs: tuple
    tail_steps: int
    tail_records: int

    @property
    def symbol(self):
        return self.role + self.word

    @property
    def steps(self):
        return 1 + self.tail_steps

    @property
    def records(self):
        return literals(self.rhs) + self.tail_records


def erasure(system):
    leaf = system.by_name['K.0']
    rev = orientation.reversed_system(system)
    rw.require(leaf.rhs[0] == 'V', 'Unexpected eraser')
    argument = rw.variable('z')
    template = orientation.discard(argument, leaf.rhs) if rev else app(leaf.lhs[1], argument)
    def call(child, path):
        return dict(kind='ih', subject=child, path=path)
    cases = []
    for i, tail in enumerate([[], [call('X', [])], [call('X', [] if rev else [0, 1]), call('Y', [])]]):
        cases.append(dict(steps=[dict(kind='primitive', rule=f'K.{i}', path=[]), *tail]))
    return dict(call=rw.to_json(template), law=rw.to_json(leaf.rhs), cases=cases)


def specialize(system, role, proof, word, pattern):
    law = rw.from_json(proof['law'])
    template = (rw.from_json(proof['call']) if 'call' in proof else
                app(rw.from_json(proof['distributor']), rw.variable('z')))
    roles = {key: rw.variable(key) for key in rw.parameters(template) if key != 'z'}
    def unfold(tree, path):
        if tree[0] == 'V':
            yield {'kind': 'ih', 'subject': tree[1], 'path': list(path)}
            return
        _, children = rw.spine(tree)
        fields = dict(zip(('X', 'Y'), children))
        for step in proof['cases'][len(children)]['steps']:
            address = [*path, *step['path']]
            if step['kind'] == 'ih':
                yield from unfold(fields[step['subject']], address)
            else:
                yield {**step, 'path': address}

    lhs = rw.instantiate(template, roles | {'z': pattern})
    trace = list(unfold(pattern, []))
    cut = next((i for i, s in enumerate(trace) if s['kind'] == 'ih'), len(trace))
    prefix, tail = trace[:cut], trace[cut:]
    rw.require(bool(prefix), 'Empty primitive expansion')
    rhs = system.replay(lhs, prefix)
    rw.require(literals(rhs) <= sum(literals(system.by_name[s['rule']].rhs) for s in prefix),
               'Macro allocates more records than its parent expansion')
    rw.require(rw.parameters(lhs) == rw.parameters(rhs)
               and all(n == 1 for n in rw.parameters(lhs).values()), 'Nonlinear macro')
    tail_rules = [s['rule'] for s in tail if s['kind'] == 'primitive']
    rw.require(all(not name.startswith(('G.', 'K.')) for name in tail_rules),
               'Residual proof depends on a removed primitive')
    holes = rw.parameters(pattern)
    end, uses = rhs, Counter()
    for step in tail:
        if step['kind'] == 'primitive':
            end = system.replay(end, [step])
            continue
        path, subject = step['path'], step['subject']
        sub = rw.at(end, path)
        env = rw.match(template, sub)
        rw.require(step['kind'] == 'ih' and subject in holes and env is not None
                   and env['z'] == rw.variable(subject), 'Invalid recursive call')
        end = rw.replace(end, path, rw.instantiate(law, env))
        uses[subject] += 1
    rw.require(end == rw.instantiate(law, roles | {'z': pattern}) and uses == holes,
               'Wrong law endpoint or recursive calls')
    return Tile(role, word, pattern, lhs, rhs, len(tail_rules),
                sum(literals(system.by_name[name].rhs) for name in tail_rules))


def fixed_rules(system):
    return [r for r in system.rules if not r.name.startswith(('G.', 'K.'))]


def rule_table(system, selected):
    def clauses(role):
        return [(t.role + '.' + t.word, t.lhs, t.rhs) for t in selected if t.role == role]
    return {'rules': [
        {'name': name, 'lhs': rw.to_json(lhs), 'rhs': rw.to_json(rhs)}
        for name, lhs, rhs in clauses('K') +
        [(r.name, r.lhs, r.rhs) for r in fixed_rules(system)] + clauses('G')]}


def check_cover(words):
    """Independently validate a prefix cut by walking the native grammar."""
    chosen = set(words)
    used = set()
    def visit(word, holes):
        if word in chosen:
            used.add(word)
            return
        rw.require(holes and any(w.startswith(word) for w in chosen), 'Missing native case')
        for tag, arity in zip('LSF', range(3)):
            visit(word + tag, holes - 1 + arity)
    visit('', 1)
    rw.require(used == chosen and len(used) == len(words), 'Redundant or overlapping clause')


def case_cost(value, selected):
    matches = [(t, env) for t in selected if (env := rw.match(t.pattern, value)) is not None]
    rw.require(len(matches) == 1, 'Ambiguous or missing distribution rule')
    tile, holes = matches[0]
    steps, records = tile.steps, tile.records
    for subtree in holes.values():
        sub_steps, sub_records = case_cost(subtree, selected)
        steps += sub_steps
        records += sub_records
    return steps, records
