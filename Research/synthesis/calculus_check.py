"""Symbolic induction and exact-endpoint checks on an expanded candidate table."""
from collections import Counter

import rewrite_certificates as rw
from native_pattern_coverage import audit_patterns
from auto_induction_law_batch import overlap_audit
from calculus_core import L, S, F, I, A, V, f, g, x, y, z, a, b, c, r, decoder


def root(system, start, label):
    return system.replay(start, [dict(rule=label, path=[])])


def native_code(term, variables):
    rw.require(rw.normal_template(term) and rw.parameters(term) == Counter(variables),
               'Derived operation must be a linear native template')


def check(layout, law, system, bodies, codes):
    partition = audit_patterns(codes)
    rw.require(partition['status'] == 'exact-partition', 'Incomplete native dispatch')
    rw.require(overlap_audit(codes)['status'] == 'orthogonal', 'Nonvariable overlap')
    E, D = layout.erase, layout.D
    # Universal erasure on a finite native e, arbitrary retained r.
    for i, (e, target) in enumerate([(L, r), (S(x), E(x, r)), (F(x, y), E(x, E(y, r)))]):
        rw.require(root(system, E(e, r), 'E.' + 'LSF'[i]) == target, 'Wrong erasure case')
    primitive = [(rule.lhs, rule.rhs) for rule in system.rules if not rule.name.startswith('D')]
    shortcuts = []

    def reach(start, target, native=()):
        # D is intentionally postponed; seven-rule systems can unfold it on open operands.
        # The only shortcuts are universal lemmas established above their point of use.
        term = start
        available = [*shortcuts, *primitive]
        for _ in range(4000):
            if term == target:
                return
            for path, sub in rw.positions(term):
                if sub[0] != 'A':
                    continue
                erase = rw.match(E(V('data'), V('keep')), sub)
                if (erase is not None and rw.normal_template(erase['data']) and
                        set(rw.parameters(erase['data'])) <= set(native)):
                    term = rw.replace(term, path, erase['keep'])
                    break
                for lhs, rhs in available:
                    env = rw.match(lhs, sub)
                    if env is not None:
                        term = rw.replace(term, path, rw.instantiate(rhs, env))
                        break
                else:
                    continue
                break
            else:
                raise ValueError('Stuck before the exact open-term endpoint')
        raise ValueError('Symbolic proof length exceeded')

    reach(A(I, z), z)
    for op, target in [(layout.B, A(f, A(g, z))), (layout.C, A(f, z, g))]:
        native_code(op(f, g), ['f', 'g'])
        lhs = A(op(f, g), z)
        reach(lhs, target)
        shortcuts.append((lhs, target))
    const = layout.const(r)
    native_code(const, ['r'])
    reach(A(const, z), E(z, r))
    shortcuts.append((A(const, z), E(z, r)))

    case = layout.bind_all([z], layout.case_call(z, a, b, c))
    native_code(case, ['a', 'b', 'c'])
    inputs = [L, S(x), F(x, y)]
    for value, target in zip(inputs, [a, A(b, x), A(c, x, y)]):
        reach(A(case, value), target, native=('a', 'b', 'c'))

    def ih(term, path, subject):
        # The caller specifies the exact immediate child; coefficients remain unrestricted.
        call = rw.at(term, path)
        env = rw.match(A(D(f, g), subject), call)
        rw.require(env is not None and call[2] == subject, 'IH must be on its exact child')
        return rw.replace(term, path, law.body(env['f'], env['g'], subject))

    for tag, value, body in zip('LSF', inputs, bodies):
        start = A(D(f, g), value)
        reduced = root(system, start, 'D' if 'D' in system.by_name else 'D.' + tag)
        reach(reduced, body)
        target = law.body(f, g, value)
        if tag == 'L':
            rw.require(body == target, 'Invalid leaf')
        elif tag == 'S':
            reach(ih(body, [], x), target)
        else:
            second = A(D(layout.B(f, S(x)), layout.B(g, S(x))), y)
            reach(ih(body, [0], x), second)
            reach(ih(second, [], y), target)

    unpack = decoder(layout, law)
    if unpack is None:
        up, uq = (g, f) if law.flip else (f, g)
        subst = D(up, uq)
        rw.require(law.body(up, uq, z) == A(A(f, z), A(g, z)), 'Incorrect direct adapter')
    else:
        native_code(unpack, [])
        reach(A(unpack, law.pack(f, g)), A(f, g))
        subst = layout.B(unpack, D(f, g))
        reach(A(subst, z), A(unpack, A(D(f, g), z)))
    native_code(subst, ['f', 'g'])
    return dict(I=I, B=layout.B(f, g), C=layout.C(f, g), K=const, Q=case, U=subst)
