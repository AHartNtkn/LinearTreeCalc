"""Use the release compiler and unshared heap with the candidate's literal table."""
from functools import lru_cache
from types import SimpleNamespace

import cost_native_synth as syntax
import auto_tied_benchmarks as suite
from auto_native_routing import operation
from elementary_tree_heap import term_from_literal, term_to_json
from distribution import L, app, checker, rw
import erasure as orientation


def inputs():
    stem = L
    left = L
    right = L
    full = L
    for _ in range(12):
        stem = checker.stem(stem)
    for _ in range(6):
        left, right = checker.fork(left, L), checker.fork(L, right)
    for _ in range(3):
        full = checker.fork(full, full)
    return dict(leaf=L, stem12=stem, left6=left, right6=right, full3=full,
                mixed=checker.fork(checker.stem(left), checker.stem(right)))


class CompilerBasis(suite.Basis):
    def __init__(self, system, proof):
        f, g, z = map(rw.variable, ('f', 'g', 'z'))
        self.templates = {
            role: term_from_literal(operation(system, role, body, ('f', 'g'))(f, g))
            for role, body in [('B', app(f, app(g, z))), ('C', app(f, z, g))]}
        self.templates['Q'] = term_from_literal(system.by_name['Q.0'].lhs[1])
        self.reversed = orientation.reversed_system(system)
        self.I = term_from_literal(orientation.I) if self.reversed else self.C(syntax.K, syntax.L)
        if self.reversed:
            true, const = orientation.projections(system)
            self.true, self.const = map(term_from_literal, (true, const))
        self.linear = lru_cache(None)(self._linear)
        adapter = next(a for a in proof['adapters'] if a['kind'] == 'substitution')
        self.adapter = suite.decode(adapter['program'])

    def compiler(self):
        ns = super().compiler()
        if self.reversed:
            ns.update(konst=lambda r: syntax.instantiate(self.const, {'r': r}),
                      K=self.true, TRUE=self.true, FALSE=syntax.K)
        return ns

    def U(self, p, q):
        return syntax.instantiate(self.adapter, {'P': p, 'Q': q})


def programs(system, proof):
    ns = CompilerBasis(system, proof).compiler()
    built = {name: ns['compile_' + name.lower()]() for name in ('Strip', 'Size', 'Equal')}
    rw.require(all(syntax.native(p) for p in built.values()), 'Nonnative program')
    return built, ns


def machine_rules(table):
    return [(r['name'], suite.decode(r['lhs']), suite.decode(r['rhs'])) for r in table['rules']]


def run_term(table, literal, schedule, limit):
    hp = suite.heap_namespace()
    hp.RULES = tuple(hp.Rule(*r) for r in machine_rules(table))
    hp.MAX_PATTERN_DEPTH = max(hp.height(r.lhs) for r in hp.RULES)
    term = rw.from_json(literal)
    rw.require(not rw.parameters(term), 'Execution requires a closed input')
    heap = hp.Heap(term_from_literal(term), schedule)
    status = heap.run(limit)
    heap.validate()
    return dict(status=status, term=term_to_json(heap.to_term()), metrics=heap.metrics())


def heap_runs(table, proof, built, ns, predicted):
    if not __debug__:
        raise RuntimeError('Run the archived heap checker with Python assertions enabled')
    hp = suite.heap_namespace()
    basis = SimpleNamespace(rules=machine_rules(table))
    measurements = []
    class MeasuredHeap(hp.Heap):
        def run(self, *args, **kwargs):
            status = super().run(*args, **kwargs)
            measurements.append(dict(allocations=self.allocated, match_visits=self.match_visits))
            return status
    hp.Heap = MeasuredHeap
    examples = suite.execute_suite(hp, basis, built, ns)
    for row, measured in zip(examples, measurements, strict=True):
        row.update(measured)
    copier = suite.decode(next(a for a in proof['adapters'] if a['kind'] == 'copy')['program'])
    copies = {}
    for name, literal in inputs().items():
        value = term_from_literal(literal)
        for schedule in ('fifo', 'lifo'):
            heap = hp.Heap(syntax.app(copier, value), schedule)
            status = heap.run(1_000_000)
            heap.validate()
            rw.require(status == 'normal' and heap.to_term() == syntax.fork(value, value),
                       'Incorrect literal copy')
            rw.require((heap.steps, heap.allocated) ==
                       (predicted['copy_' + name], predicted['alloc_' + name]),
                       'Heap disagrees with the symbolic recurrence')
            copies[name + '_' + schedule] = dict(steps=heap.steps, allocations=heap.allocated,
                                                  peak=heap.peak_state, match_visits=heap.match_visits)
    return dict(program_examples=examples, copies=copies)


def measured_coordinates(results):
    metrics = {}
    for example in results['program_examples']:
        for key in ('steps', 'peak_records', 'allocations', 'match_visits'):
            metrics[example['name'] + ' ' + key] = example[key]
    for name, example in results['copies'].items():
        for key in ('peak', 'match_visits'):
            metrics[name + ' ' + key] = example[key]
    return metrics
