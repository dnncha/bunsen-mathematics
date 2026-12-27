import hashlib
import json
import sys
from pathlib import Path

import networkx as nx

HERE = Path(__file__).parent


def perfect(graph, remaining):
    if not remaining:
        yield []
        return
    u = min(remaining)
    for v in sorted(remaining.intersection(graph[u])):
        for tail in perfect(graph, remaining - {u, v}):
            yield [(u, v), *tail]


def marked(graph, matching):
    mark = graph.copy()
    nx.set_edge_attributes(mark, False, "pair")
    for a, b in matching:
        mark[a][b]["pair"] = True
    return mark


def expand(graph):
    full = nx.Graph()
    v = len(graph)
    for a, b, is_pair in graph.edges(data="pair"):
        if is_pair:
            full.add_edge(a, b)
        else:
            nx.add_path(full, [a, v, v + 1, b])
            v += 2
    return full


def inspect(graph, example):
    total = usable = 0
    usable_pairs = []
    classes = []
    for matching in perfect(graph, set(graph)):
        total += 1
        groups = {v: i for i, pair in enumerate(matching) for v in pair}
        quotient = nx.Graph(
            (groups[a], groups[b]) for a, b in graph.edges if groups[a] != groups[b]
        )
        if any(nx.triangles(quotient).values()):
            continue
        usable += 1
        usable_pairs.append(matching)
        value = marked(graph, matching)
        for rep in classes:
            if nx.is_isomorphic(
                value, rep, edge_match=lambda a, b: a["pair"] == b["pair"]
            ):
                break
        else:
            classes.append(value)
    result = {
        "vertices": len(graph),
        "edges": graph.size(),
        "girth": nx.girth(graph),
        "bipartite": nx.is_bipartite(graph),
        "minimum_degree": min(dict(graph.degree()).values()),
        "valid_matchings": usable_pairs,
        "perfect": total,
        "valid": usable,
        "marked_classes": len(classes),
        "expanded_girth": [nx.girth(expand(c)) for c in classes],
    }
    if example is not None:
        match = next(
            nx.isomorphism.GraphMatcher(example, graph).isomorphisms_iter(), None
        )
        if match is not None:
            result["bunsen_map"] = [match[i] for i in range(len(example))]
            pairs = [(match[i], match[i + 1]) for i in range(0, len(example), 2)]
            other = expand(marked(graph, pairs))
            if nx.girth(other) < 14 or not nx.is_isomorphic(expand(example), other):
                raise ValueError("mapped matching does not reproduce witness")
    return result


def compare(folder):
    case = json.loads((HERE / "projection.json").read_text())["projections"][0]
    pairs = [(i, i + 1) for i in range(0, case["r"], 2)]
    example = marked(nx.Graph([*pairs, *case["ends"]]), pairs)
    results = {}
    for name in ("18e29", "20e34", "22e39", "24e45"):
        file = folder / f"c345_n{name}.s6"
        data = file.read_bytes()
        rows = []
        for line in data.splitlines():
            graph = nx.from_sparse6_bytes(line)
            if f"{len(graph)}e{graph.size()}" != name or nx.girth(graph) < 6:
                raise ValueError(f"invalid catalogue input {file}")
            rows.append(inspect(graph, example if len(graph) == len(example) else None))
        results[file.name] = {
            "sha256": hashlib.sha256(data).hexdigest(),
            "graphs": rows,
        }
    if (
        sum("bunsen_map" in row for item in results.values() for row in item["graphs"])
        != 1
    ):
        raise ValueError("expected one isomorphic catalogue entry")
    return results


if __name__ == "__main__":
    print(json.dumps(compare(Path(sys.argv[1])), sort_keys=True))
