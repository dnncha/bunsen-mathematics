import json
from itertools import combinations
from pathlib import Path

import igraph as ig
from pysat.formula import IDPool
from pysat.solvers import Solver


def labels(a, b, odd):
    pool = IDPool()
    with Solver(name="m22") as s:
        rows = range(a)
        cols = range(a, a + b)
        sides = [cols] * a + [rows] * b
        width = [1 + odd] + [1] * (a + b - 1)

        def bits(v, w):
            return [pool.id((v, w, k)) for k in range(width[v])]

        for v, side in enumerate(sides):
            if width[v] == 1:
                s.add_clause([-bits(v, side[0])[0]])
            else:
                for w in side:
                    x, y = bits(v, w)
                    s.add_clause([x, -y])
            s.add_clause([-bits(v, w)[0] for w in side])
            s.add_clause([bits(v, w)[-1] for w in side])
        for i, j in combinations(rows, 2):
            for u, v in combinations(cols, 2):
                flips = []
                for x, y, z in [(i, u, v), (j, u, v), (u, i, j), (v, i, j)]:
                    for m, n in zip(bits(x, y), bits(x, z)):
                        f = pool.id((m, n))
                        flips.append(f)
                        for clause in (
                            [m, n, -f],
                            [-m, -n, -f],
                            [m, -n, f],
                            [-m, n, f],
                        ):
                            s.add_clause(clause)
                for f in flips:
                    s.add_clause([x for x in flips if x != f])
        while s.solve():
            model = s.get_model()

            def endpoint(v, w):
                return (
                    2 * v
                    + int(odd and v > 0)
                    + sum(model[i - 1] > 0 for i in bits(v, w))
                )

            yield [(endpoint(i, j), endpoint(j, i)) for i in rows for j in cols]
            s.add_clause([-x for x in model])


def generate():
    data = {}
    for r in [*range(8, 20), 21, 23]:
        m, odd = divmod(r, 2)
        core = [(i, i + 1) for i in range(odd, r, 2)] + ([(0, 1)] if odd else [])
        types = {}
        sizes = sorted({m // 2, m - m // 2} if odd else {m // 2})
        totals = []
        for a in sizes:
            count = 0
            for links in labels(a, m - a, odd):
                count += 1
                edges = core + [
                    (i, j)
                    for k, (u, v) in enumerate(links)
                    for i, j in [
                        (u, r + 2 * k),
                        (r + 2 * k, r + 2 * k + 1),
                        (r + 2 * k + 1, v),
                    ]
                ]
                g = ig.Graph(r + 2 * len(links), edges)
                key = tuple(
                    sorted(g.permute_vertices(g.canonical_permutation()).get_edgelist())
                )
                if key not in types:
                    assert g.girth() >= 14 and g.is_connected() and min(g.degree()) >= 2
                    types[key] = links
            totals.append(count)
        print(r, totals, len(types), flush=True)
        data[r] = dict(totals=totals, classes=sorted(types.values()))
    Path("small.json").write_text(json.dumps(data, sort_keys=True) + "\n")


if __name__ == "__main__":
    generate()
