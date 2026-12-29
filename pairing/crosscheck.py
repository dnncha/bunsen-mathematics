import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import igraph as ig
import networkx as nx
from pysat.solvers import Solver


def canonical(g):
    return tuple(sorted(g.permute_vertices(g.canonical_permutation()).get_edgelist()))


def shapes():
    low = {13: 36}
    for n in range(13, 1, -1):
        low[n - 1] = low[n] - 2 * low[n] // n
    level = {(): ig.Graph(1)}
    for n in range(2, 14):
        previous, level = level, {}
        for g in previous.values():
            start = max(0, low[n] - g.ecount())
            end = min(min(g.degree()) + 1, 36 - g.ecount())
            for d in range(start, end + 1):
                for vertices in combinations(range(n - 1), d):
                    if any(g.are_adjacent(i, j) for i, j in combinations(vertices, 2)):
                        continue
                    if any(g.degree(i) + (i in vertices) < d for i in range(n - 1)):
                        continue
                    h = ig.Graph(n, g.get_edgelist() + [(v, n - 1) for v in vertices])
                    level.setdefault(canonical(h), h)
        print(n, low[n], len(level), flush=True)
    return {
        key: g for key, g in level.items() if min(g.degree()) >= 2 and g.is_connected()
    }


def alternate(g):
    incidence = [(v, w) for v in range(13) for w in sorted(g.neighbors(v))]
    var = {e: i + 1 for i, e in enumerate(incidence)}
    with Solver(name="cadical195") as s:
        for i in range(13):
            row = [var[i, j] for j in sorted(g.neighbors(i))]
            s.add_clause([-row[0]])
            s.add_clause(row)
        for a, b in combinations(range(13), 2):
            for c, d in combinations(
                sorted(set(g.neighbors(a)) & set(g.neighbors(b))), 2
            ):
                if a > c:
                    continue
                corners = [(a, c, d), (b, c, d), (c, a, b), (d, a, b)]
                for triple in combinations(corners, 3):
                    for signs in product([-1, 1], repeat=3):
                        s.add_clause(
                            [
                                t * var[i, j]
                                for (i, u, v), t in zip(triple, signs)
                                for j in (u, v)
                            ]
                        )
        while s.solve():
            m = s.get_model()
            yield tuple((i, j) for i, j in incidence if m[var[i, j] - 1] > 0)
            s.add_clause([-v for v in m])


def fingerprint(g):
    rows = g.get_adjlist()
    result = []
    for i in range(len(rows)):
        counts = [int(i == j) for j in range(len(rows))]
        trace = []
        for _ in range(32):
            counts = [sum(counts[k] for k in row) for row in rows]
            trace.append(counts[i])
        result.append(tuple(trace))
    return tuple(sorted(result))


def assignments(g, rows):
    if not rows:
        return set()
    permutations = g.get_automorphisms_vf2()
    found = set()
    for row in rows:
        marks = [
            (a // 2, b // 2, a % 2)
            for x, y in row["links"]
            for a, b in [(x, y), (y, x)]
        ]
        assert len(marks) == 72 and {(a, b) for a, b, _ in marks} == {
            (i, j) for i in range(13) for j in g.neighbors(i)
        }
        orbit = set()
        for p in permutations:
            values = {(p[i], p[j]): x for i, j, x in marks}
            word = tuple(
                (i, j)
                for i, j in sorted(values)
                if values[i, j] != values[i, min(g.neighbors(i))]
            )
            orbit.add(word)
        assert not orbit.intersection(found)
        assert len(orbit) * row["aut"] == len(permutations)
        found.update(orbit)
    return found


def perfect(rows, remaining):
    if not remaining:
        yield []
        return
    u = min(remaining)
    for v in rows[u] & remaining:
        for rest in perfect(rows, remaining - {u, v}):
            yield [(u, v)] + rest


def allowed(rows, matching):
    groups = {v: i for i, pair in enumerate(matching) for v in pair}
    q = [
        {groups[w] for v in pair for w in rows[v]} - {i}
        for i, pair in enumerate(matching)
    ]
    return not any(q[i] & q[j] for i in range(13) for j in q[i])


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    records = json.loads(Path("census.json").read_text())
    items = shapes()
    assert len(records) == len(items) == 113
    data = json.loads(Path("graphs.json").read_text())
    examples = {
        k: fingerprint(ig.Graph(98, v["edges"]))
        for k, v in data.items()
        if k.startswith("26")
    }
    full = {examples["26-mixed"]}
    compressed = {}
    counts = Counter()
    for name, row in records.items():
        h = ig.Graph(13, list(nx.from_graph6_bytes(name.encode()).edges()))
        items.pop(canonical(h))
        assert h.is_bipartite() == row["bipartite"]
        words = set(alternate(h))
        assert len(words) == row["count"] and words == assignments(h, row["classes"])
        counts[h.is_bipartite()] += 1
        for index, record in enumerate(row["classes"]):
            core = [(2 * i, 2 * i + 1) for i in range(13)]
            links = record["links"]
            g = ig.Graph(
                98,
                core
                + [
                    (i, j)
                    for k, (a, b) in enumerate(links)
                    for i, j in [
                        (a, 26 + 2 * k),
                        (26 + 2 * k, 27 + 2 * k),
                        (27 + 2 * k, b),
                    ]
                ],
            )
            assert g.is_connected() and g.is_simple() and g.girth() == 14
            assert sorted(g.degree()[:26]) == record["degrees"] and min(g.degree()) >= 2
            assert record["degrees"].count(2) <= 1
            key = fingerprint(g)
            assert key not in full
            full.add(key)
            f = ig.Graph(26, core + links)
            assert f.girth() == record["girth"] and f.is_simple()
            if f.girth() >= 6:
                small = fingerprint(f)
                if small in compressed:
                    assert f.isomorphic_vf2(compressed[small][0])
                else:
                    rows = list(map(set, f.get_adjlist()))
                    good = [
                        m for m in perfect(rows, set(range(26))) if allowed(rows, m)
                    ]
                    compressed[small] = (f, len(good), len(compressed))
                print(
                    name,
                    index,
                    "graph",
                    compressed[small][2],
                    "matchings",
                    compressed[small][1],
                    flush=True,
                )
    assert len(compressed)==6 and sorted(item[1] for item in compressed.values())==[1,2,3,3,3,3]
    assert sum(len(row['classes']) for row in records.values())==13
    assert sum(x['girth']>=6 for row in records.values() for x in row['classes'])==8
    assert not items and len(full) == 14 and set(examples.values()) <= full
    print(
        "Bipartiteness",
        counts,
        "unmarked graphs",
        len(full),
        "unmarked compressions",
        len(compressed),
    )


if __name__ == "__main__":
    check()
