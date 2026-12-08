"""Compare the search catalog with the original compiler study on shared coordinates."""
import csv
import io
import json
import sys

from distribution import load_parent, rw
from workloads import CompilerBasis, suite

FAMILIES = ('auto_tied', 'auto_law37', 'auto_partition_payload', 'auto_constant')


def efficient(vectors):
    distinct = set(vectors.values())
    winners = {v for v in distinct if not any(
        u != v and all(x <= y for x, y in zip(u, v, strict=True)) for u in distinct)}
    return {key for key, v in vectors.items() if v in winners}


def compare(root, catalog):
    sizes, runs = {}, {}
    helper_names = example_names = None
    programs = ('Strip', 'Size', 'Equal')
    for family in FAMILIES:
        path = root / 'research' / (family + '_benchmarks_results.json')
        for row in json.loads(path.read_text())['results']:
            name = 'archive/' + row['id']
            helpers = row['routing_helper_sizes']
            if helper_names is None:
                helper_names = sorted(helpers)
            rw.require(sorted(helpers) == helper_names and len(helpers) == 10 and name not in sizes,
                       'Different helper suite or ambiguous archive ID')
            sizes[name] = tuple([*(row['program_sizes'][p] for p in programs),
                                 *(helpers[h] for h in helper_names)])
            if row.get('examples'):
                examples = {e['name']: e for e in row['examples'] if e['correct']}
                if example_names is None:
                    example_names = sorted(examples)
                rw.require(sorted(examples) == example_names and len(examples) == 17,
                           'Incomplete or different example suite')
                runs[name] = sizes[name] + tuple(examples[e][k] for e in example_names
                                                 for k in ('steps', 'peak_records'))
    parents = {}
    with catalog.open() as source:
        for row in csv.DictReader(source):
            name = row['id']
            parent = name.split('+')[0]
            if parent not in parents:
                system, proof = load_parent(root, parent)
                basis = CompilerBasis(system, proof)
                parents[parent] = suite.routing_helpers(basis.compiler(), basis)
            helpers = parents[parent]
            rw.require(sorted(helpers) == helper_names and name not in sizes, 'Invalid search row')
            sizes[name] = tuple([*(int(row[p.lower() + '_program']) for p in programs),
                                 *(helpers[h] for h in helper_names)])
            if 'Size L steps' in row:
                runs[name] = sizes[name] + tuple(int(row[e + ' ' + k]) for e in example_names
                                                 for k in ('steps', 'peak_records'))
    sf, ef = efficient(sizes), efficient(runs)
    print(f'{len(sf)} size-frontier labels among {len(sizes)}; '
          f'{len(ef)} execution-frontier labels among {len(runs)} measured', file=sys.stderr)
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator='\n')
    writer.writerow(['id', 'size_pareto', 'execution_pareto', *programs, *helper_names,
                     *(e + ' ' + k for e in example_names for k in ('steps', 'peak_records'))])
    for name in sorted(sf | ef):
        writer.writerow([name, int(name in sf), int(name in ef) if name in runs else '',
                         *runs.get(name, sizes[name] + ('',) * (2 * len(example_names)))])
    return stream.getvalue()
