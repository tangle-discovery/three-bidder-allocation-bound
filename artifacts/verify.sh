#!/usr/bin/env bash
# Check the five statements using the installed Lean and Mathlib environment.
#   1. lean/Proof.lean compiles with no output (no error, no sorry warning);
#   2. each of the five theorems depends only on propext, Classical.choice, Quot.sound;
#   3. the type of each proved theorem is the same Lean term as in the frozen artifacts/Statement.lean.
# From the repository root: bash artifacts/verify.sh
# Set MATHLIB to a prepared Mathlib checkout. Put lake on PATH or set ELAN_HOME.
# Ends with one line: VERIFY_OK 5/5 ... (exit 0), VERIFY_FAIL ... (exit 1) or VERIFY_UNKNOWN ... (exit 4).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$here")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# A code page is the file in one fenced block: accept either the file or its .md page.
fetch() { # fetch <path without .md> <destination>
  if [ -f "$1" ]; then cp "$1" "$2"
  elif [ -f "$1.md" ]; then awk -v f="$(printf '\140\140\140')" 'index($0, f) == 1 {n++; next} n == 1 {print}' "$1.md" > "$2"
  else echo "VERIFY_UNKNOWN: missing $1"; exit 4; fi
}
fetch "$root/lean/Proof.lean" "$work/Proof.lean"
fetch "$here/Statement.lean" "$work/Statement.lean"

for d in "${MATHLIB:-}"; do
  if [ -n "$d" ] && [ -d "$d/.lake" ]; then mathlib="$d"; break; fi
done
for b in "${ELAN_HOME:-}/bin"; do
  if [ -x "$b/lake" ]; then PATH="$b:$PATH"; fi
done
if [ -z "${mathlib:-}" ] || ! command -v lake >/dev/null; then
  echo "VERIFY_UNKNOWN: no pinned Lean and Mathlib found; set MATHLIB and put lake on PATH"; exit 4
fi
cd "$mathlib"
echo "toolchain: $(cat lean-toolchain), Mathlib $(git rev-parse HEAD 2>/dev/null || echo unknown)"

names="thm3_core thm3_limit thm3_negative cor3b_chain cor3b_instance"

# 0. no forbidden token, and the frozen text survives apart from its five sorry lines
if grep -nE 'sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|set_option' "$work/Proof.lean"; then
  echo "VERIFY_FAIL: forbidden token in Proof.lean"; exit 1
fi
lost="$(diff "$work/Statement.lean" "$work/Proof.lean" | grep '^<' | grep -vc '^<   sorry$')"
if [ "$lost" != "0" ]; then echo "VERIFY_FAIL: $lost frozen lines other than sorry are missing from Proof.lean"; exit 1; fi

# 1. the proof compiles with no output
start=$(date +%s)
out="$(lake env lean "$work/Proof.lean" 2>&1)"; code=$?
echo "lake env lean Proof.lean: exit $code, $(( $(date +%s) - start )) s, output: ${out:-<none>}"
if [ $code -ne 0 ] || [ -n "$out" ]; then echo "VERIFY_FAIL: Proof.lean does not compile cleanly"; exit 1; fi

# 2. axioms of the five theorems
cp "$work/Proof.lean" "$work/Check.lean"
for n in $names; do echo "#print axioms MaxminN3Verify.$n" >> "$work/Check.lean"; done
ax="$(lake env lean "$work/Check.lean" 2>&1)"; echo "$ax"
good=0
for n in $names; do
  if echo "$ax" | grep -qxF "'MaxminN3Verify.$n' depends on axioms: [propext, Classical.choice, Quot.sound]"; then good=$((good + 1)); fi
done
if [ $good -ne 5 ]; then echo "VERIFY_FAIL: only $good of 5 theorems have exactly the three standard axioms"; exit 1; fi

# 3. the proved statements are the frozen statements, compared as Lean terms
{
  cat "$work/Proof.lean"
  sed -n '/^open MeasureTheory/,$p' "$work/Statement.lean" | sed 's/MaxminN3Verify/MaxminN3VerifyFrozen/'
  cat <<'LEAN'

open Lean Elab Command in
run_cmd do
  for n in [`thm3_core, `thm3_limit, `thm3_negative, `cor3b_chain, `cor3b_instance] do
    let a ← liftCoreM (getConstInfo (`MaxminN3Verify ++ n))
    let b ← liftCoreM (getConstInfo (`MaxminN3VerifyFrozen ++ n))
    if a.type == b.type && a.levelParams == b.levelParams then
      logInfo m!"SAME_TYPE {n}"
    else
      throwError m!"DIFFERENT_TYPE {n}"
LEAN
} > "$work/Compare.lean"
cmp="$(lake env lean "$work/Compare.lean" 2>&1)"
same="$(echo "$cmp" | grep -c 'SAME_TYPE')"
echo "$cmp" | grep 'SAME_TYPE\|DIFFERENT_TYPE\|error'
if [ "$same" != "5" ]; then echo "VERIFY_FAIL: only $same of 5 statements match the frozen file"; exit 1; fi

echo "VERIFY_OK 5/5 theorems proved; statements identical to the frozen file; axioms propext, Classical.choice, Quot.sound only"
