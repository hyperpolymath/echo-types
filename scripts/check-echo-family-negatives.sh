#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
set -euo pipefail

fixture_dir=verification/echo-family
scratch=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/echo-family-negatives.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT

expect_refl_rejected() {
  local fixture=$1 claim=$2 line status=0
  local diagnostic="$scratch/diagnostic.txt"

  if ! line=$(awk '
    /refl[[:space:]]*-- expected type error$/ { line = FNR; count++ }
    END { if (count != 1) exit 1; print line }
  ' "$fixture"); then
    printf '%s: expected exactly one marked refl\n' "$claim" >&2
    return 1
  fi

  agda --no-libraries --ignore-interfaces --safe --without-K --cubical-compatible --color=never -i proofs/agda -i "$(dirname "$fixture")" "$fixture" > "$diagnostic" 2>&1 || status=$?
  cat "$diagnostic"

  # Agda 2.7.0.1 reserves 42 for typechecking errors, including some
  # setup failures. Require the term mismatch at this proof expression.
  if [[ "$status" -eq 42 ]] && awk -v location="${fixture##*/}:$line," '
    index($0, location) && /:[0-9]+,[0-9]+(-[0-9]+)?$/ { target = 1; next }
    target { message = message " " $0 }
    END {
      gsub(/[[:space:]]+/, " ", message)
      exit !(target && message ~ / != / &&
             message ~ /when checking that the expression refl has type /)
    }
  ' "$diagnostic"; then
    printf '%s: rejected at the expected equality proof\n' "$claim"
  else
    printf '%s: expected a type mismatch at the marked refl (Agda exit %s)\n' "$claim" "$status" >&2
    return 1
  fi
}

expect_refl_rejected "$fixture_dir/UnsectionedMutant.agda" mutant-decoder

# Keep the original module header and source line numbers, checking the
# three claims in isolation because Agda stops at the first type error.
for rung in 5 6 7; do
  isolated="$scratch/UnsectionedSlice2Mutant.agda"
  awk -v rung="$rung" '
    /^-- Rung [567] mutant:/ {
      in_mutants = 1
      selected = ($3 == rung)
      if (selected) found++
    }
    { print (!in_mutants || selected) ? $0 : "" }
    END { if (found != 1) exit 1 }
  ' "$fixture_dir/UnsectionedSlice2Mutant.agda" > "$isolated"
  expect_refl_rejected "$isolated" "mutant$rung"
done
