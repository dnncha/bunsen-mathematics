import json
import sys
from pathlib import Path

import networkx as nx

import catalogue
import classification
import uniqueness

base = Path(__file__).parent / "priority"


def check(name, value):
    actual = json.loads(json.dumps(value))
    if actual != json.loads((base / (name + ".json")).read_text()):
        raise ValueError(f"{name} differs from the reference run")
    print(f"{name} reproduced")


assignments = classification.verify()
expected = json.loads((base / "classification.json").read_text())
if expected["assignments"] != assignments:
    raise ValueError("assignment counts differ")
print("Constructions and assignment orbits verified")
check("uniqueness", uniqueness.classify())
if len(sys.argv) > 1:
    folder = Path(sys.argv[1])
    check("catalogue", catalogue.compare(folder))
    for r, c in ((4, 5), (4, 6), (5, 5), (5, 6)):
        n = 2 * (r + c)
        graph = nx.Graph(classification.construction(r, c)["ends"])
        graph.add_edges_from((i, i + 1) for i in range(0, n, 2))
        source = folder / f"c345_n{n}e{graph.size()}.s6"
        reference = nx.from_sparse6_bytes(source.read_bytes().splitlines()[0])
        if not nx.is_isomorphic(graph, reference):
            raise ValueError(f"catalogue mismatch at {r} by {c}")
    print("All four compressions at budgets 18, 20 and 22 matched the catalogue")
    comparison = classification.comparison(folder / "c345_n24e45.s6")
    check("classification", {"assignments": assignments, "compressed": comparison})
else:
    print(
        "Optional catalogue checks skipped. Pass the folder of four sparse6 files to include them."
    )
