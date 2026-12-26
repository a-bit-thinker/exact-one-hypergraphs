#!/bin/sh
# Check the theorem statements, replay the kernel proofs and test the witnesses.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build
lake env lean -s65536 Check.lean
lake env leanchecker --verbose ExactOne
output=$(mktemp)
trap 'rm -f "$output"' EXIT
python3 -IBS examples/witnesses.py > "$output"
diff -u examples/table.txt "$output"
for n in 7 20; do
    python3 -IBS examples/witnesses.py --edges "$n" > "$output"
    diff -u "examples/edges-$n.txt" "$output"
done
echo 'All 20 constructions and both edge lists match.'
