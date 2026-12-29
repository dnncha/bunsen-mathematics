import json
from itertools import combinations
from pathlib import Path

import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver


def signatures(graph, rows=13):
    pool = IDPool()
    with Solver(name="m22") as sat:
        for i in graph:
            variables = [pool.id((i, j)) for j in sorted(graph[i])]
            sat.add_clause([-variables[0]])
            sat.add_clause(variables)
        for i, j in combinations(range(rows), 2):
            for a, b in combinations(set(graph[i]) & set(graph[j]), 2):
                bits = []
                for x, y, z in [(i, a, b), (j, a, b), (a, i, j), (b, i, j)]:
                    u, v = pool.id((x, y)), pool.id((x, z))
                    w = pool.id((x, min(y, z), max(y, z)))
                    bits.append(w)
                    for clause in ([u, v, -w], [-u, -v, -w], [u, -v, w], [-u, v, w]):
                        sat.add_clause(clause)
                for clause in combinations(bits, 3):
                    sat.add_clause(list(clause))
        while sat.solve():
            model = set(sat.get_model())
            yield frozenset(
                (i, j) for i in graph for j in graph[i] if pool.id((i, j)) in model
            )
            sat.add_clause([-x for x in model])


import subprocess
import sys
from collections import Counter

import igraph as ig


def canonical(n, edges):
    g = ig.Graph(n, edges)
    return tuple(sorted(g.permute_vertices(g.canonical_permutation()).get_edgelist()))


def census(executable):
    out = {}
    cmd = [executable, "-ctd2", "13", "36:36"]
    shapes = subprocess.check_output(cmd).splitlines()
    assert shapes
    for line in shapes:
        shape = nx.from_graph6_bytes(line)
        count = 0
        types = {}
        for ones in signatures(shape):
            count += 1
            links = [
                (2 * i + ((i, j) in ones), 2 * j + ((j, i) in ones))
                for i, j in sorted(shape.edges)
            ]
            core = [(2 * i, 2 * i + 1) for i in range(13)]
            edges = core + [
                (i, j)
                for k, (a, b) in enumerate(links)
                for i, j in [(a, 26 + 2 * k), (26 + 2 * k, 27 + 2 * k), (27 + 2 * k, b)]
            ]
            key = canonical(98, edges)
            if key not in types:
                g = ig.Graph(98, edges)
                f = ig.Graph(26, core + links)
                assert g.girth() >= 14 and min(g.degree()) >= 2 and g.is_connected()
                types[key] = dict(
                    links=links,
                    degrees=sorted(g.degree()[:26]),
                    girth=int(f.girth()),
                    aut=g.count_automorphisms(),
                )
        out[line.decode()] = dict(
            count=count,
            bipartite=nx.is_bipartite(shape),
            classes=sorted(types.values(), key=lambda x: x["links"]),
        )
        print(
            line.decode(),
            nx.is_bipartite(shape),
            count,
            len(types),
            Counter((min(x["degrees"]), x["girth"], x["aut"]) for x in types.values()),
            flush=True,
        )
    Path("census.json").write_text(json.dumps(out, sort_keys=True) + "\n")


if __name__ == "__main__":
    census(sys.argv[1])
