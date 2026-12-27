#!/bin/sh
set -eu
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for module in Bounds Quotient Strict Placement Shapes Dense Near Holes Four Arrays Sharp Graph Walk Stars Census Links Lifts Rigidity Count Examples Theorem Equality Profiles Core Balance Rich Frame Recognize Structure TokenData Boards Pattern Chart ShortRows Normalize Tokens Moves Classification Relabel Transport Isomorphism Conclusion
do
  lean -j1 -o "$build/$module.olean" "$module.lean" > "$build/$module.log" || {
    cat "$build/$module.log"
    exit 1
  }
  cat "$build/$module.log"
done
grep -h "^'GirthFourteen" "$build"/*.log | LC_ALL=C sort > "$build/actual"
diff -u axioms.txt "$build/actual"
