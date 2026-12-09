"""Synthesize a shared routing role, a distribution invariant, and a native clause cover."""
from itertools import permutations
import re
import subprocess

from calculus_core import Law, WRAPS, cuts, f, fork_target, g, V


def term(t):
    if t[0] == 'A':
        return f'(ap {term(t[1])} {term(t[2])})'
    return 'leaf' if t[0] == 'D' else t[1]


def choice(index, values):
    result = values[-1]
    for i in reversed(range(len(values) - 1)):
        result = f'(ite (= {index} {i}) {values[i]} {result})'
    return result


def wrappers(value):
    out = []
    for word in WRAPS:
        expr = value
        for tag in word:
            expr = [f'(ap leaf {expr})', f'(ap (ap leaf leaf) {expr})',
                    f'(ap (ap leaf {expr}) leaf)'][tag]
        out.append(expr)
    return out


ROUTES = list(permutations('abz'))


def routing_constraints():
    """One ternary lane must implement composition, exchange, and all three case endpoints."""
    query = [
        '(declare-datatypes () ((Expr aa bb cc ff gg zz xx yy ident '
        '(konst (held Expr)) (call (fn Expr) (arg Expr)))))',
        # Only the native handler values encountered in these routing equations may be erased.
        '(define-fun native ((t Expr)) Bool (or (= t aa) (= t bb) (= t cc) '
        '(= t (konst aa)) (= t (konst bb)) (= t (konst cc))))',
        '(define-fun act ((p Expr) (q Expr)) Expr '
        '(ite (= p ident) q (ite (and ((_ is konst) p) (native q)) (held p) (call p q))))',
    ]
    def constraint(selector, fields, children, expected):
        terms = []
        for i, j, k in ROUTES:
            expr = f'(act {fields[i]} (act {fields[j]} {fields[k]}))'
            for child in children:
                expr = f'(act {expr} {child})'
            terms.append(expr)
        return f'(assert (= {choice(selector, terms)} {expected}))'

    handlers = dict(a='(konst aa)', b='(konst bb)', z='(konst cc)')
    query.extend([
        constraint('lr', dict(a='ff', b='gg', z='zz'), [], '(call ff (call gg zz))'),
        constraint('sr', dict(a='ff', b='ident', z='zz'), ['gg'], '(call (call ff zz) gg)'),
        constraint('lr', handlers, [], 'aa'),
        constraint('sr', handlers, ['xx'], '(call bb xx)'),
        constraint('fr', handlers, ['xx', 'yy'], '(call (call cc xx) yy)'),
    ])
    return query


def synthesize(layout, max_rules=9):
    target = fork_target(layout)
    ps, qs = cuts(target, f, V('u')), cuts(target, g, V('v'))
    names = ['fork', 'flip', 'lp', 'rp', 'pi', 'qi', 'forward', 'dl', 'ds', 'df', 'lr', 'sr', 'fr']
    limits = [2, 2, len(WRAPS), len(WRAPS), len(ps), len(qs), 2, 2, 2, 2, 6, 6, 6]
    query = ['(declare-datatypes () ((Tree leaf f g u v (ap (l Tree) (r Tree)))))']
    for name, limit in zip(names, limits):
        query += [f'(declare-const {name} Int)', f'(assert (and (<= 0 {name}) (< {name} {limit})))']
    query.extend(routing_constraints())
    # Each native constructor must be covered exactly once by the selected D clauses.
    query += [f'(assert (= (+ forward {branch}) 1))' for branch in ('dl', 'ds', 'df')]
    query += [f'(assert (<= (+ 6 forward dl ds df) {max_rules}))']
    query += [f'(define-fun P () Tree {choice("pi", list(map(term, ps)))})',
              f'(define-fun Q () Tree {choice("qi", list(map(term, qs)))})',
              '(define-fun first () Tree (ite (= flip 0) P Q))',
              '(define-fun second () Tree (ite (= flip 0) Q P))',
              f'(define-fun left () Tree {choice("lp", wrappers("first"))})',
              f'(define-fun right () Tree {choice("rp", wrappers("second"))})',
              '(assert (=> (= fork 0) (and (= lp 0) (= rp 0))))',
              f'(assert (= (ite (= fork 0) (ap first second) (ap (ap leaf left) right)) {term(target)}))']
    with subprocess.Popen(['z3', '-in', '-smt2'], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as solver:
        def send(line):
            solver.stdin.write(line + '\n')
            solver.stdin.flush()
        def read():
            line = solver.stdout.readline().strip()
            if not line or line.startswith('(error'):
                raise RuntimeError(f'Z3 protocol failure: {line}')
            return line
        try:
            send('\n'.join(query))
            while True:
                send('(check-sat)')
                status = read()
                if status == 'unsat':
                    return
                if status != 'sat':
                    raise RuntimeError(f'Incomplete law synthesis: {status}')
                send('(get-value (' + ' '.join(names) + '))')
                model = read()
                while model.count('(') > model.count(')'):
                    model += ' ' + read()
                vals = dict(re.findall(r'\((\w+) (\d+)\)', model))
                nums = [int(vals[name]) for name in names]
                law = Law(*nums[:4])
                p, q = ps[nums[4]], qs[nums[5]]
                if law.pack(p, q) != target:
                    raise ValueError('Model does not assemble the recursive call')
                send('(assert (not (and ' + ' '.join(f'(= {n} {vals[n]})' for n in names) + ')))')
                leaf_route, stem_route, fork_route = [''.join(ROUTES[i]) for i in nums[-3:]]
                if (leaf_route, stem_route) != ('abz', 'baz'):
                    raise ValueError('Unexpected shared routing model')
                yield law, p, q, bool(nums[6]), ['zab', 'zba'].index(fork_route)
        finally:
            send('(exit)')
