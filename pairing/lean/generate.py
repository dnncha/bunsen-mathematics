import json
from pathlib import Path

graphs = json.loads(Path("../graphs.json").read_text())
out = ["import Equality", "namespace GirthFourteen", "set_option maxHeartbeats 24000000", "set_option maxRecDepth 8192"]
for key, data in graphs.items():
    n, r = data["order"], data["selected"]
    g = "w" + str(n) + (key[3:].replace("-", "") if n == 98 else "")
    a = [[] for _ in range(n)]
    for x, y in data["edges"]:
        a[x].append(y)
        a[y].append(x)
    queue = [0]
    dist = [n] * n
    dist[0] = 0
    for x in queue:
        for y in a[x]:
            if dist[y] == n:
                dist[y] = dist[x] + 1
                queue.append(y)
    out.extend([f"def {g} : Graph := fun x => {a}.getD x []",
        f"theorem {g}Ok : Eligible {g} {n} {r} :=",
        f"  certified (d := fun x => {dist}.getD x 0) (by decide +kernel)",
        f"#print axioms {g}Ok"])
    if r >= 23:
        u, v = zip(*[[z for y in a[x] if y >= r for z in a[y] if z != x][:2] for x in range(r)])
        out.extend([f"theorem {g}Unique : UniqueSet {g} {n} {r} :=",
            f"  private_sound (u := fun x => {list(u)}.getD x 0) (v := fun x => {list(v)}.getD x 0) (by decide +kernel)",
            f"#print axioms {g}Unique"])
    if key == "26-mixed":
        t = [next(y for y in a[x] if y >= r) for x in [20, 23]]
        f = [x ^ 1 for x in range(20)] + [t[0],22,21,t[1],25,24] + [0]*(n-r)
        f[t[0]], f[t[1]] = 20, 23
        out.extend([f"def extended := {list(range(26))+t}",f"def partner (x : Nat) := {f}.getD x 0"])
out.append("end GirthFourteen")
Path("Witnesses.lean").write_text("\n\n".join(out)+"\n")
