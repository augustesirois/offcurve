#!/bin/sh
# Check the proofs, build the program and run the LiteSVM tests against it.
# Optional argument: the number of steps in each random run (default 2000).
set -e
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/CheckAxioms.lean
mkdir -p build
lake exe lean-svm build Program Program.entrypoint -o build/otc.so
ls -l build/otc.so
cd litesvm && cargo run --release --quiet -- ../build/otc.so "${1:-2000}"
