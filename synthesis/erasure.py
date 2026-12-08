"""Move the structurally erased operand into the operator's captured field."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_induction_law_certificate as check
from auto_native_routing import operation
import rewrite_certificates as rw

L, app, fork, stem = rw.DELTA, rw.application, check.fork, check.stem
I = fork(L, L)


def discard(erased, retained):
    return app(fork(L, erased), retained)


def reversed_system(system):
    return system.by_name['K.0'].lhs[2][0] == 'V'


def projections(system):
    """Return the exact native TRUE and constant template, checking their open prefixes."""
    f, g, z, r = map(rw.variable, ('f', 'g', 'z', 'r'))
    B = operation(system, 'B', app(f, app(g, z)), ('f', 'g'))
    C = operation(system, 'C', app(f, z, g), ('f', 'g'))
    const = C(stem(L), r)

    def abstract(term):
        if term == r:
            return I
        left, right = term[1:]
        if right == r:
            return left
        if 'r' in rw.parameters(left):
            return C(abstract(left), right)
        return B(left, abstract(right))

    true = abstract(const)
    for start, target in [(app(I, r), r), (app(stem(L), z, r), discard(z, r)),
                          (app(const, z), discard(z, r)), (app(true, r), const)]:
        end = system.normalize(start)
        rw.require(end['status'] == 'normal' and end['result'] == target,
                   'Incorrect identity or Boolean projection')
    rw.require(rw.normal_template(true) and rw.normal_template(const), 'Nonnative projection')
    return true, const


def replace_identity(term, old):
    if term == old:
        return I
    if term[0] == 'A':
        return app(replace_identity(term[1], old), replace_identity(term[2], old))
    return term


def reverse(system, proof, parent):
    x, y, r = map(rw.variable, ('x', 'y', 'r'))
    clauses = [(discard(L, r), r), (discard(stem(x), r), discard(x, r)),
               (discard(fork(x, y), r), discard(x, discard(y, r)))]
    parent_erase = app(fork(L, r), x)
    entries = []
    for rule in system.rules:
        lhs, rhs = rule.lhs, rule.rhs
        if rule.name.startswith('K.'):
            lhs, rhs = clauses[int(rule.name[-1])]
        if rule.name.startswith('Q.'):
            outer = rw.match(parent_erase, rhs)
            rw.require(outer is not None, 'Case lacks its outer erasure')
            inner = rw.match(parent_erase, outer['r'])
            rw.require(inner is not None, 'Case lacks its inner erasure')
            rhs = discard(outer['x'], discard(inner['x'], inner['r']))
        entries.append(dict(name=rule.name, lhs=rw.to_json(lhs), rhs=rw.to_json(rhs)))
    candidate = read_table(entries)
    true, _ = projections(candidate)
    old_identity = check.identity(system)
    adapters = {a['kind']: replace_identity(rw.from_json(a['program']), old_identity)
                for a in proof['adapters']}
    law = rw.from_json(proof['law'])
    a, b, c, d, z = map(rw.variable, ('a', 'b', 'c', 'd', 'z'))
    if law == app(a, app(b, z, c), app(d, z)):
        # The law a ((b z) c) (d z) needs a first projection in b.
        distributor = rw.from_json(proof['distributor'])
        def adapter(p, q):
            return rw.instantiate(distributor, dict(a=p, c=L, b=true, d=q))
        adapters = dict(substitution=adapter(check.P, check.Q), copy=adapter(L, I))
    checked = check.produce_certificate(candidate, 'reversed-' + parent, 'rules.json', law,
                                        adapters['substitution'], adapters['copy'])
    return candidate, checked


def read_table(entries):
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'rules.json'
        path.write_text(json.dumps(dict(rules=entries)))
        return rw.RewriteSystem(path)


def pack_cases(system, proof):
    """Fold nested erasures into one K fork on branches outside the adapter proofs."""
    protected = {step['rule'] for derivation in proof['adapters'] + proof['cases']
                 for step in derivation['steps'] if step['kind'] == 'primitive'}
    erase_fork = system.by_name['K.2']
    entries = []
    for rule in system.rules:
        rhs = rule.rhs
        if rule.name.startswith('Q.') and rule.name not in protected:
            # Invert one exact parent contraction, preserving linear opaque handlers.
            env = rw.match(erase_fork.rhs, rhs)
            rw.require(env is not None, 'No matching erasure fold')
            rhs = rw.instantiate(erase_fork.lhs, env)
            rw.require(system.replay(rhs, [dict(rule='K.2', path=[])]) == rule.rhs,
                       'Fold does not recover the exact original case')
        entries.append(dict(name=rule.name, lhs=rw.to_json(rule.lhs), rhs=rw.to_json(rhs)))
    candidate = read_table(entries)
    checked = dict(proof, rules_sha256=candidate.sha256, calculus='packed-' + proof['calculus'])
    check.check_certificate(candidate, checked)
    return candidate, checked
