import json
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

import igraph as ig
from pysat.card import CardEnc
from pysat.solvers import Solver


def columns(a, b, odd):
    choices = [range(2 + odd)] + [range(2)] * (a - 1)
    pool = [
        (x, (0,) + y)
        for x in product(*choices)
        for y in product(range(2), repeat=a - 1)
        if any(y)
    ]
    corners = list(combinations(range(a), 2))

    @lru_cache(None)
    def compatible(index):
        x, y = pool[index]
        mask = 0
        for k, (u, v) in enumerate(pool):
            for i, j in corners:
                if (
                    abs(x[i] - u[i])
                    + abs(x[j] - u[j])
                    + (y[i] != y[j])
                    + (v[i] != v[j])
                    < 2
                ):
                    break
            else:
                mask |= 1 << k
        return mask

    def extend(cells, mask):
        if len(cells) == b:
            if all(
                {0, 1 + int(i == 0 and odd)} <= {pool[j][0][i] for j in cells}
                for i in range(a)
            ):
                yield cells
            return
        while mask:
            k = (mask & -mask).bit_length() - 1
            rest = mask & compatible(k) if len(cells) < b - 1 else 0
            yield from extend(cells + [k], rest)
            mask ^= 1 << k

    for k, (x, y) in enumerate(pool):
        if not any(x[odd:]):
            for cells in extend([k], compatible(k)):
                yield [
                    (
                        int(i > 0 and odd) + 2 * i + pool[c][0][i],
                        odd + 2 * (a + j) + pool[c][1][i],
                    )
                    for j, c in enumerate(cells)
                    for i in range(a)
                ]


def expand(r, links):
    edges = [(i, i + 1) for i in range(r % 2, r, 2)] + ([(0, 1)] if r % 2 else [])
    for i, (u, v) in enumerate(links):
        w = r + 2 * i
        edges.extend([(u, w), (w, w + 1), (w + 1, v)])
    return ig.Graph(r + 2 * len(links), edges)


def minimum_sets(g, r):
    n = g.vcount()
    with Solver(
        name="cadical195",
        bootstrap_with=CardEnc.atmost(list(range(1, n + 1)), bound=r).clauses,
    ) as s:
        for i in range(n):
            s.add_clause([j + 1 for j in g.neighbors(i)])
            if g.degree(i) > 2:
                s.add_clause([i + 1])
        count = 0
        while s.solve():
            solution = [x for x in s.get_model() if 1 <= x <= n]
            assert len(solution) == r
            count += 1
            s.add_clause([-x for x in solution])
        assert count
        return count


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    from collections import Counter
    from math import factorial, prod

    data = json.loads(Path("small.json").read_text())
    for r in [*range(8, 20), 21, 23]:
        m, odd = divmod(r, 2)
        ref = [expand(r, links) for links in data[str(r)]["classes"]]

        def key(g):
            return tuple(
                sorted(g.permute_vertices(g.canonical_permutation()).get_edgelist())
            )

        classes = set()
        totals = []
        for a in sorted({m // 2, m - m // 2} if odd else {m // 2}):
            b = m - a
            count = 0
            for links in columns(a, b, odd):
                words = [
                    tuple(u for u in links[j * a : (j + 1) * a]) for j in range(1, b)
                ]
                values = [tuple((x, y % 2) for x, y in w) for w in words]
                count += factorial(b - 1) // prod(
                    factorial(n) for n in Counter(values).values()
                )
                classes.add(key(expand(r, links)))
            totals.append(count)
        assert (
            totals == data[str(r)]["totals"]
            and classes == set(map(key, ref))
            and len(ref) == len(classes)
        )
        assert all(not g.isomorphic_vf2(h) for g, h in combinations(ref, 2))
        assert all(
            g.girth() >= 14 and g.is_connected() and min(g.degree()) >= 2 for g in ref
        )
        print(
            r,
            totals,
            len(classes),
            sorted(Counter(minimum_sets(g, r) for g in ref).items()),
            flush=True,
        )


if __name__ == "__main__":
    check()
