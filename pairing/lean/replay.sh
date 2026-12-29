#!/bin/sh
set -eu
lean --version | grep 'version 4.16.0,'
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
python3 - "$build" <<'PY'
import hashlib, pathlib, re, sys, zipfile
base = pathlib.Path('note1.zip')
if hashlib.sha256(base.read_bytes()).hexdigest() != 'fffb83dbdcf3f78f7211891bc5f28d23eb3da7f5dfcddcc8b6a159812b1afa03':
    raise ValueError('Note 1 supplement mismatch')
out = pathlib.Path(sys.argv[1])
with zipfile.ZipFile(base) as archive:
    for name in archive.namelist():
        if name.endswith('.lean'):
            (out / pathlib.Path(name).name).write_bytes(archive.read(name))
for p in pathlib.Path('.').glob('*.lean'):
    target = out / p
    if target.exists():
        raise ValueError(p)
    target.write_bytes(p.read_bytes())
for p in out.glob('*.lean'):
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', p.read_text()):
        raise ValueError(f'Unexpected proof directive in {p.name}')
PY
here=$PWD
cd "$build"
check() {
  for i do
    echo "checking $i"
    lean -j2 -o "$i.olean" "$i.lean" > "$i.log" 2>&1 || { cat "$i.log"; return 1; }
    cat "$i.log"
  done
}
check Graph Rigidity
check Examples &
earlier=$!
check Walk Placement Quotient Dense Near Stars Census Links Lifts Count Equality
check Witnesses Parity Pairing Geometry &
pid=$!
check Bounds Strict Agreements Thirteen Star Mixed Upper Saturation Extensions Profiles Core Balance Rich Shapes Frame Recognize Matched Cycles Suppression Compression Matching
check Holes Four Arrays Sharp
wait "$earlier"
check Theorem Structure Earlier
wait "$pid"
check Maxima Concrete
grep -h "^'GirthFourteen" *.log | LC_ALL=C sort > actual
if grep -Ev "depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$|does not depend on any axioms$" actual; then exit 1; fi
diff -u "$here/axioms.txt" actual
echo 'Proof replay passed'
