"""Three-opcode linear tree calculi. All constructors below expand to Δ/application."""
from dataclasses import dataclass
from itertools import permutations, product

import rewrite_certificates as rw

L, A, V = rw.DELTA, rw.application, rw.variable


def S(t):
    return A(L, t)


def F(t, u):
    return A(L, t, u)


f, g, x, y, z, a, b, c, r = map(V, 'fgxyzabcr')
I = F(L, L)


@dataclass(frozen=True)
class Layout:
    side: int
    swap: int
    order: tuple

    @property
    def name(self):
        return f'{self.side}{self.swap}-' + ''.join(map(str, self.order))

    def fields(self, control, payload):
        return F(payload, control) if self.side else F(control, payload)

    def erase(self, item, keep):
        return A(self.fields(L, item), keep)

    def D(self, first, second):
        if self.swap:
            first, second = second, first
        return self.fields(S(first), second)

    def T(self, item, first, second, last):
        slots = item, first, second
        i, j, k = self.order
        return A(self.fields(F(slots[i], slots[j]), slots[k]), last)

    def B(self, first, second):
        return self.T(L, first, second, z)[1]

    def C(self, first, second):
        return self.T(S(second), first, I, z)[1]

    def bind(self, atom, body):
        rw.require(rw.parameters(body)[atom[1]] == 1, 'Expected a linear binder')
        if body == atom:
            return I
        left, right = body[1:]
        if right == atom and rw.normal_template(left):
            return left
        if atom[1] in rw.parameters(left):
            return self.C(self.bind(atom, left), right)
        return self.B(left, self.bind(atom, right))

    def bind_all(self, atoms, body):
        for atom in reversed(atoms):
            body = self.bind(atom, body)
        rw.require(rw.normal_template(body), 'Abstraction produced an active program')
        return body

    def const(self, keep):
        var = V('_discard')
        return self.bind_all([var], self.erase(var, keep))

    def case_call(self, item, leaf, stem, fork):
        return self.T(item, self.const(leaf), self.const(stem), self.const(fork))

    def core(self, fork_order):
        # The stem dispatcher becomes exchange with b=I; its leaf is composition.
        pair = A(a, b) if fork_order == 0 else A(b, a)
        return [
            ('E.L', self.erase(L, r), r),
            ('E.S', self.erase(S(x), r), self.erase(x, r)),
            ('E.F', self.erase(F(x, y), r), self.erase(x, self.erase(y, r))),
            ('T.L', self.T(L, a, b, z), A(a, A(b, z))),
            ('T.S', self.T(S(x), a, b, z), A(b, A(a, z), x)),
            ('T.F', self.T(F(x, y), a, b, z), A(z, pair, x, y)),
        ]


def layouts():
    return (Layout(side, swap, order) for side, swap, order in
            product(range(2), range(2), permutations(range(3))))


# Unary wrappers around a hole. 0 is empty, the other indices append one or two tags.
WRAPS = [()] + [(i,) for i in range(3)] + list(product(range(3), repeat=2))


def wrap(word, val):
    for tag in word:
        if tag == 0:
            val = S(val)
        elif tag == 1:
            val = F(L, val)
        else:
            val = F(val, L)
    return val


@dataclass(frozen=True)
class Law:
    fork: int
    flip: int
    left: int
    right: int

    def pack(self, p, q):
        if self.flip:
            p, q = q, p
        if not self.fork:
            return A(p, q)
        return F(wrap(WRAPS[self.left], p), wrap(WRAPS[self.right], q))

    def body(self, p, q, v):
        return self.pack(A(p, v), A(q, v))

    @property
    def name(self):
        kind = 'pair' if self.fork else 'app'
        return f'{kind}{self.flip}-{self.left}-{self.right}'


def fork_target(layout):
    # Separate formal copies of x enforce independent ownership of the two routes.
    return layout.D(layout.B(f, S(V('u'))), layout.B(g, S(V('v'))))


def cuts(target, captured, arg):
    return [t for _, t in rw.positions(target)
            if set(rw.parameters(t)) == {captured[1], arg[1]}]


def dispatch(layout, law, p_end, q_end):
    left = layout.bind_all([V('u')], p_end)
    right = layout.bind_all([V('v')], q_end)
    return [law.body(f, g, L),
            A(layout.D(layout.B(f, L), layout.B(g, L)), x),
            A(layout.D(left, right), x, y)]


def direct_table(layout, bodies, fork_order):
    return layout.core(fork_order) + [
        ('D.' + tag, A(layout.D(f, g), pattern), rhs)
        for tag, pattern, rhs in zip('LSF', (L, S(x), F(x, y)), bodies, strict=True)]


def factored_table(layout, bodies, fork_order):
    handlers = [layout.bind_all([*children, f, g], body)
                for children, body in zip([[], [x], [x, y]], bodies, strict=True)]
    rhs = A(layout.case_call(z, *handlers), f, g)
    return layout.core(fork_order) + [('D', A(layout.D(f, g), z), rhs)]


def entries(table):
    return [dict(name=name, lhs=rw.to_json(lhs), rhs=rw.to_json(rhs))
            for name, lhs, rhs in table]


def decoder(layout, law):
    """Unwrap a native law stencil with two opaque holes, then apply them."""
    if not law.fork:
        # For a flipped direct law swap the D coefficients at the call site.
        return None
    left, right, arg = map(V, ('_left', '_right', '_arg'))
    def unwrap(word, term):
        for tag in reversed(word):
            if tag == 0:
                code = layout.case_call(arg, L, I, L)
            else:
                pick = right if tag == 1 else left
                other = left if tag == 1 else right
                projection = layout.bind_all([left, right], layout.erase(other, pick))
                code = layout.case_call(arg, L, L, projection)
            term = A(layout.bind_all([arg], code), term)
        return term
    p = unwrap(WRAPS[law.left], left)
    q = unwrap(WRAPS[law.right], right)
    handler = layout.bind_all([left, right], A(q, p) if law.flip else A(p, q))
    return layout.bind_all([arg], layout.case_call(arg, L, L, handler))
