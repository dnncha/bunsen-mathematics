import json
from itertools import combinations
from pathlib import Path

import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver


def signatures(graph, rows=5):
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


def orbit(graph, example):
    ends = {
        (u // 2, v // 2): u % 2 for a, b in example["ends"] for u, v in [(a, b), (b, a)]
    }
    source = nx.Graph(ends.keys())
    for renaming in nx.isomorphism.GraphMatcher(source, graph).isomorphisms_iter():
        labels = {(renaming[i], renaming[j]): x for (i, j), x in ends.items()}
        yield frozenset(
            (i, j)
            for (i, j), value in labels.items()
            if value != labels[i, min(graph[i])]
        )


def classify():
    example = json.loads(Path(__file__).with_name("projection.json").read_text())[
        "projections"
    ][0]
    report = {}
    for shape, second in [
        ("same_row", (0, 6)),
        ("same_column", (1, 5)),
        ("disjoint", (1, 6)),
    ]:
        graph = nx.complete_bipartite_graph(5, 6)
        graph.remove_edges_from([(0, 5), second])
        possibilities = set(signatures(graph))
        expected = set(orbit(graph, example))
        report[shape] = {
            "feasible": len(possibilities),
            "from_bunsen": len(expected),
            "unexplained": len(possibilities - expected),
        }
        if possibilities != expected:
            raise ValueError(report)
    if not any(row["feasible"] for row in report.values()):
        raise ValueError("missing witness")
    return report


if __name__ == "__main__":
    print(json.dumps(classify(), sort_keys=True))
