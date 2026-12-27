import hashlib
import json
import sys
from pathlib import Path

import networkx as nx

from catalogue import inspect
from uniqueness import orbit, signatures


def construction(rows, columns, extension=""):
    ends = []
    ordinary = [(0, 0), (1, 1), (0, 1), (1, 0)]
    for i, (a, b) in enumerate(ordinary[:rows]):
        for j in range(columns):
            bit = j % 2
            x, y = [(bit, a), (1 ^ a ^ b ^ bit, b), (b ^ bit, a ^ b)][j // 2]
            ends.append([2 * i + x, 2 * (rows + j) + y])
    for i in range(4, rows):
        for j in range(columns):
            if i == 4 and j < 4:
                x, y = j // 2, j % 2
            elif i == 5 and extension == "same" and j < 4:
                x, y = j // 2, 1 ^ (j % 2)
            elif i == 5 and extension == "different" and j not in (2, 3):
                x, y = int(j >= 4), (j % 2) ^ int(j < 2)
            else:
                continue
            ends.append([2 * i + x, 2 * (rows + j) + y])
    return {"ends": ends}


def expand(example, budget):
    g = nx.Graph()
    g.add_edges_from((i, i + 1) for i in range(0, budget, 2))
    for u, v in example["ends"]:
        w = len(g)
        nx.add_path(g, (u, w, w + 1, v))
    return g


def shapes(rows, columns, holes):
    current = [nx.complete_bipartite_graph(rows, columns)]
    for _ in range(holes):
        smaller = []
        for graph in current:
            for edge in graph.edges:
                candidate = graph.copy()
                candidate.remove_edge(*edge)
                if min(dict(candidate.degree).values()) < 2:
                    continue
                if not any(nx.is_isomorphic(candidate, other) for other in smaller):
                    smaller.append(candidate)
        current = smaller
    return current


def verify():
    families = {
        (4, 5, 0): [construction(4, 5)],
        (4, 6, 0): [construction(4, 6)],
        (5, 5, 1): [construction(5, 5)],
        (4, 7, 0): [],
        (5, 6, 2): [construction(5, 6)],
        (4, 8, 0): [],
        (5, 7, 3): [],
        (6, 6, 4): [construction(6, 6, mode) for mode in ("same", "different")],
    }
    for m in range(4, 9):
        r, c = m // 2, (m + 1) // 2
        families[r, c, 0] = [construction(r, c)]
    original = json.loads(Path(__file__).with_name("projection.json").read_text())
    report = {}
    for (r, c, holes), examples in families.items():
        budget = 2 * (r + c)
        order = budget + 2 * (r * c - holes)
        for example in examples:
            g = expand(example, budget)
            if len(g) != order or not nx.is_connected(g) or nx.girth(g) < 14:
                raise ValueError((r, c, holes, "order, connectivity or girth"))
            if any(not any(j < budget for j in g[i]) or g.degree[i] < 2 for i in g):
                raise ValueError((r, c, holes, "domination or degree"))
            if budget >= 18 and {i for i in g if g.degree[i] > 2} != set(range(budget)):
                raise ValueError("unrecognizable pairs")
        if budget < 18:
            continue
        counts = []
        recovered = set()
        for graph in shapes(r, c, holes):
            found = set(signatures(graph, r))
            expected = set()
            for index, example in enumerate(examples):
                relabelled = set(orbit(graph, example))
                if relabelled:
                    recovered.add(index)
                if expected & relabelled:
                    raise ValueError("duplicate class")
                expected.update(relabelled)
            if expected != found:
                raise ValueError((r, c, holes, graph.edges, len(found), len(expected)))
            if (r, c) == (5, 6) and found != set(
                orbit(graph, original["projections"][0])
            ):
                raise ValueError("different from the initial witness")
            counts.append(len(found))
        if recovered != set(range(len(examples))):
            raise ValueError("missing class")
        report[f"{r}x{c}-{holes}"] = sorted(counts)
    return report


def comparison(path):
    data = path.read_bytes()
    catalogue = json.loads(
        Path(__file__).with_name("priority").joinpath("catalogue.json").read_text()
    )
    if hashlib.sha256(data).hexdigest() != catalogue["c345_n24e45.s6"]["sha256"]:
        raise ValueError("unexpected catalogue input")
    target = nx.from_sparse6_bytes(data.strip())
    report = {}
    for mode in ("same", "different"):
        edges = construction(6, 6, mode)["ends"]
        graph = nx.Graph(edges + [[i, i + 1] for i in range(0, 24, 2)])
        if nx.girth(graph) != 6 or graph.size() != 44:
            raise ValueError("unexpected compression")
        info = inspect(graph, None)
        additions = []
        for u, v in nx.non_edges(graph):
            if nx.shortest_path_length(graph, u, v) < 5:
                continue
            larger = graph.copy()
            larger.add_edge(u, v)
            match = next(
                nx.isomorphism.GraphMatcher(larger, target).isomorphisms_iter()
            )
            additions.append(
                {"edge": [u, v], "catalogue_map": [match[i] for i in range(24)]}
            )
        report[mode] = {
            "perfect": info["perfect"],
            "valid": info["valid"],
            "marked_classes": info["marked_classes"],
            "diameter": nx.diameter(graph),
            "additions": additions,
        }
    return report


if __name__ == "__main__":
    result = {"assignments": verify()}
    if len(sys.argv) > 1:
        result["compressed"] = comparison(Path(sys.argv[1]))
    print(json.dumps(result, sort_keys=True))
