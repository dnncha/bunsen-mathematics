#!/bin/sh
set -eu
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for module in Bounds Quotient Strict Holes Four Graph Rigidity Examples
do
  lean -j1 -o "$build/$module.olean" "$module.lean" > "$build/$module.log" || {
    cat "$build/$module.log"
    exit 1
  }
  cat "$build/$module.log"
done
grep -h "^'GirthFourteen" "$build"/*.log | LC_ALL=C sort > "$build/actual"
diff -u axioms.txt "$build/actual"
