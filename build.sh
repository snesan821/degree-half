#!/bin/bash
# Rebuild and check everything in this folder, one step after another:
#   the Lean proofs, a second check of every compiled module by leanchecker, the axioms,
#   the numerical tests and the PDF.
# Needs elan (https://github.com/leanprover/elan), python3 and tectonic. Run this once before:
#   cd lean && lake exe cache get
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
log=$(mktemp)
trap 'rm -f "$log"' EXIT

cd lean
if grep -nwE 'sorry|admit|native_decide|axiom|unsafe' Statement.lean CoverStatement.lean Half.lean Infinite.lean Half/*.lean Infinite/*.lean |
  grep -vE '#print axioms|`sorryAx`'; then
  echo "unexpected word in a Lean file"; exit 1
fi
lake build | tee "$log"
want=$(cat Statement.lean CoverStatement.lean Infinite/*.lean | grep -c '^#print axioms')
got=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$log" || true)
all=$(grep -c 'depends on axioms' "$log" || true)
echo "axiom lines: $got of $want use exactly the three standard axioms, $all in all"
[ "$got" = "$want" ] && [ "$all" = "$want" ]

# One module per process keeps the memory small. Half.lean and Infinite.lean only import the
# others, and their names would make leanchecker load a whole folder at once.
want=0
got=0
for f in Half/*.lean Statement.lean CoverStatement.lean Infinite/*.lean; do
  m=${f%.lean}
  m=${m//\//.}
  want=$((want + 1))
  lake env leanchecker -v "$m" | tee "$log"
  if [ "$(grep -ciE '^replaying ' "$log")" = 1 ]; then got=$((got + 1)); fi
done
echo "leanchecker: $got of $want modules"
[ "$got" = "$want" ]

cd ..
python3 verify.py
${TECTONIC:-tectonic} paper.tex
echo "BUILD COMPLETE"
