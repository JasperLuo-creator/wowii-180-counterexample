#!/usr/bin/env bash
set -euo pipefail
bundle="$(cd "$(dirname "$0")" && pwd)"
checkout="$(cd "${1:?Usage: ./verify.sh /path/to/formal-conjectures}" && pwd)"
cd "$checkout"
test "$(git rev-parse HEAD)" = 1cb942dd555764d5e0f3e6c52f8fe9410107b3c8 || {
  echo "Please use the pinned Formal Conjectures revision from README.md." >&2
  exit 1
}
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Tactic FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
lake build FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$bundle"/local180/*.lean "$build/"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  cd "$1"
  for f in Witness Accounting Tree Counterexample Bridge180 Counting180 TreeBridge180; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
' verify "$build"
