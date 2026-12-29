import json
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path

from search import adjacency, distance_girth, join


def frame():
    for u, v in product(range(2), repeat=2):
        yield [
            (x ^ p, y) for x, y in ((0, u), (1 ^ u ^ v, v), (v, u ^ v)) for p in (0, 1)
        ]


def compatible(row, other):
    for i, j in combinations(range(len(row)), 2):
        if None in (row[i], row[j], other[i], other[j]):
            continue
        a, b = row[i]
        c, d = row[j]
        e, f = other[i]
        g, h = other[j]
        if abs(a - c) + abs(e - g) + (b != f) + (d != h) < 2:
            return False
    return True


def extensions():
    for xs in product(range(3), repeat=6):
        for ys in product(range(2), repeat=6):
            row = list(zip(xs, ys))
            if all(compatible(row, full) for full in frame()):
                yield row


def star(bit):
    return [(j // 2, j % 2 ^ bit) for j in range(6)]


E = [(0, 0), (0, 1), (1, 0), (1, 1), None, None]
F = [(0, 1), (0, 0), None, None, (1, 0), (1, 1)]
H = [None, None, (0, 1), (0, 0), (1, 1), (1, 0)]
D = [(0, 1), (0, 0), (1, 1), (1, 0), None, None]


def arrays():
    core = list(frame())
    for m in range(4, 10):
        count = m // 2
        rows = [core[i] for i in (0, 3, 1, 2)[:count]]
        rows[0] = [(2 * x, y) for x, y in rows[0]]
        yield str(2 * m + 1), m - count, rows, [3] + [2] * (count - 1)
    yield "21", 5, core + [star(0)], [2] * 4 + [3]
    yield "23", 6, core + [star(0)], [2] * 4 + [3]
    yield "25", 6, core + [star(0), D], [2] * 4 + [3, 2]
    yield "26-mixed", 6, core + [star(0), star(1)], [2] * 4 + [3, 3]
    yield "26-pairs", 6, core + [E, F, H], [2] * 7
    yield "26-odd-cycle", 6, core + [E, D], [2] * 7


def build(name, columns, rows, sizes):
    starts = [2 * columns + sum(sizes[:i]) for i in range(len(sizes))]
    r = 2 * columns + sum(sizes)
    edges = [(i, i + 1) for i in range(0, 2 * columns, 2)]
    for start, size in zip(starts, sizes):
        edges.extend((start + j, start + j + 1) for j in range(size - 1))
    links = [
        (start + cell[0], 2 * j + cell[1])
        for start, row in zip(starts, rows)
        for j, cell in enumerate(row[:columns])
        if cell is not None
    ]
    if name == "26-odd-cycle":
        links.extend([(24, 20), (25, 22), (24, 8), (25, 10)])
    n = r
    for u, v in links:
        n = join(edges, n, u, v, 3)
    graph = adjacency(n, edges)
    assert r == int(name.split("-")[0])
    assert n == (r + 2 * ((r // 2) ** 2 // 4) if r < 25 else {25: 93, 26: 98}[r])
    assert min(map(len, graph)) >= 2 and all(min(row) < r for row in graph)
    girth = distance_girth(graph)[1]
    assert girth >= 14
    assert girth == min(detour(graph, i, j) + 1 for i, j in edges)
    if r in (23, 25, 26):
        assert min(sum(x >= r for x in row) for row in graph[:r]) >= 2
    if name == "26-pairs":
        small = adjacency(r, edges[:13] + links)
        assert distance_girth(small)[1] >= 6 and len(links) + 13 == 49
        contracted = adjacency(13, [(i // 2, j // 2) for i, j in links])
        assert distance_girth(contracted)[1] == 4
    if name == "26-odd-cycle":
        quotient = adjacency(13, [(i // 2, j // 2) for i, j in links])
        cycle = (12, 10, 0, 6, 4)
        assert all(j in quotient[i] for i, j in zip(cycle, cycle[1:] + cycle[:1]))
    if name == "26-mixed":
        added = [min(v for v in graph[u] if v >= r) for u in (20, 23)]
        matching = edges[:10] + [(21, 22), (24, 25), (20, added[0]), (23, added[1])]
        assert all(j in graph[i] for i, j in matching)
        assert sorted(x for pair in matching for x in pair) == sorted(
            list(range(r)) + added
        )
    return dict(
        order=n,
        girth=girth,
        degree_counts=dict(Counter(map(len, graph))),
        selected=r,
        edges=edges,
    )


def detour(graph, a, b):
    seen = {a}
    front = {a}
    for depth in range(1, len(graph)):
        front = {j for i in front for j in graph[i] if (i, j) != (a, b)} - seen
        if b in front:
            return depth
        seen.update(front)
    return len(graph)


def exceptions(r):
    m = r // 2
    target = m * m // 4 if r < 25 else {25: 34, 26: 36}[r]
    for k in range(1, m):
        for b in range(1, min(k, r - 2 * k) + 1):
            bound = min(
                comb(k, 2), max(a * (k - a) for a in range(k - b + 1)) + comb(b, 2)
            )
            if bound >= target:
                yield (k, b, bound)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = list(extensions())
    assert len(rows) == 12
    pairs = [(a, b) for a, b in combinations(rows, 2) if compatible(a, b)]
    assert len(pairs) == 12
    assert all(all(x[1] != y[1] for x, y in zip(a, b)) for a, b in pairs)
    print(
        "Full P3 rows including leaf order",
        len(rows),
        "unordered compatible pairs",
        len(pairs),
    )
    for r in [*range(9, 26, 2), 26]:
        print(r, list(exceptions(r)))
    result = {}
    for args in arrays():
        name = args[0]
        record = build(*args)
        result[name] = record
        print(name, record["order"], record["girth"], record["degree_counts"])
    encoded = json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n"
    target = Path(__file__).with_name("graphs.json")
    if target.exists():
        assert target.read_text() == encoded
    else:
        print("graphs", encoded.strip())


if __name__ == "__main__":
    main()
