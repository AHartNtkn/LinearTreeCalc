"""Finite SMT encoding. Only a complete UNSAT-terminated enumeration is returned."""
import re
import subprocess

from distribution import literals, rw


def integer_sum(parts):
    parts = list(parts)
    if not parts:
        return '0'
    return parts[0] if len(parts) == 1 else '(+ ' + ' '.join(parts) + ')'


def selections(tiles, fixed, max_rules, max_rhs, copy_bound, adapter_steps):
    words = [t.symbol for t in tiles]
    nodes = set(words)
    formula = ['(set-logic QF_LIA)']
    formula.extend(f'(declare-const {w} Bool)' for w in words)
    for word in words:
        if word + 'L' in nodes:
            continue
        cover = integer_sum(f'(ite {word[:n]} 1 0)' for n in range(2, len(word) + 1))
        formula.append(f'(assert (= {cover} 1))')
    count = integer_sum(f'(ite {w} 1 0)' for w in words)
    if len(fixed) > max_rules or (max_rhs is not None and
                                  any(literals(r.rhs) > max_rhs for r in fixed)):
        return
    formula.append(f'(assert (<= {count} {max_rules - len(fixed)}))')
    if max_rhs is not None:
        formula.extend(f'(assert (not {t.symbol}))' for t in tiles if literals(t.rhs) > max_rhs)

    if copy_bound:
        tree, budget = copy_bound
        # Equal subtrees share an SMT variable for their cost. Each occurrence
        # still contributes once to the sum, including equal siblings.
        costs = {}
        def cost(value):
            if value in costs:
                return costs[value]
            symbol = f'cost{len(costs)}'
            costs[value] = symbol
            formula.append(f'(declare-const {symbol} Int)')
            for t in tiles:
                if t.role != 'G':
                    continue
                env = rw.match(t.pattern, value)
                if env is not None:
                    rhs = integer_sum([str(t.steps), *(cost(v) for v in env.values())])
                    formula.append(f'(assert (=> {t.symbol} (= {symbol} {rhs})))')
            return symbol
        total = cost(tree)
        formula.append(f'(assert (<= (+ {total} {adapter_steps}) {budget}))')

    with subprocess.Popen(['z3', '-in', '-smt2'], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as solver:
        def send(command):
            solver.stdin.write(command + '\n')
            solver.stdin.flush()
        def read():
            line = solver.stdout.readline()
            if not line or line.startswith('(error'):
                raise RuntimeError(f'Z3 protocol failure: {line.strip()}')
            return line.strip()
        try:
            send('\n'.join(formula))
            while True:
                send('(check-sat)')
                status = read()
                if status == 'unsat':
                    break
                if status != 'sat':
                    raise RuntimeError(f'Incomplete SMT search: {status}')
                send('(get-value (' + ' '.join(words) + '))')
                answer = read()
                while answer.count('(') > answer.count(')'):
                    answer += ' ' + read()
                values = dict(re.findall(r'\(([KG][LSF]+) (true|false)\)', answer))
                if set(values) != nodes:
                    raise RuntimeError(f'Incomplete solver assignment: {answer}')
                selected = [t for t in tiles if values[t.symbol] == 'true']
                # Every selection is an exact cover. A proper superset cannot be one.
                send('(assert (not (and ' + ' '.join(t.symbol for t in selected) + ')))')
                yield selected
        finally:
            send('(exit)')
