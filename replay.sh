#!/bin/sh
set -eu
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
check_modules() {
  for module do
    printf 'Checking %s\n' "$module"
    lean -j1 -o "$build/$module.olean" "$module.lean" > "$build/$module.log" || {
      cat "$build/$module.log"
      exit 1
    }
    cat "$build/$module.log"
  done
}
check_modules Graph Rigidity Examples Deletion &
graphs=$!
check_modules Profiles TokenData Tokens Boards Moves &
moves=$!
check_modules Bounds Quotient Strict Placement Shapes Dense Near Holes Four Arrays Sharp &
arrays=$!
failed=0
for job in "$graphs" "$moves" "$arrays"; do
  wait "$job" || failed=1
done
test "$failed" -eq 0
check_modules Walk Stars Census Links Lifts Count Theorem Equality Core Balance Rich Frame Recognize Structure
check_modules Pattern Chart ShortRows Normalize Classification Relabel Transport Isomorphism Conclusion
check_modules Matched Cycles Suppression Compression Signed Correspondence Bijection MatchingBound Corollary
grep -h "^'GirthFourteen" "$build"/*.log | LC_ALL=C sort > "$build/actual"
diff -u axioms.txt "$build/actual"
