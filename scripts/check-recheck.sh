#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Check the Rocq and Lean recheck legs and fail on any axiom.
# Usage: scripts/check-recheck.sh [rocq|lean|all]. Needs coqc on PATH and
# LEAN set to the lean binary (scripts/setup-recheck.sh provides both).
# Save stdout and stderr if a receipt is needed.
set -euo pipefail
cd "$(dirname "$0")/.."
want="${1:-all}"
case "$want" in
  all|rocq|lean) ;;
  *) printf 'usage: %s [rocq|lean|all]\n' "$0" >&2; exit 2 ;;
esac
printf 'Source commit: %s\n' "$(git rev-parse HEAD)"

# Each leg file and the headlines of its PWG record (PROOF-STATUS.adoc). Each
# headline must have its own assumption check: a check on a supporting lemma
# never stands in for one.
legs=(EchoSearchExample EchoLossVariance)
rocq_headlines_EchoSearchExample=(search_double_6_decided search_as_echo search_as_cost search_as_dec search_as_feasible)
lean_headlines_EchoSearchExample=(searchDouble6Decided searchAsEcho searchAsCost searchAsDec searchAsFeasible)
rocq_headlines_EchoLossVariance=(mu_unit_l mu_unit_r mu_assoc mu_natural mu_degrade no_recovery_ordered no_all_grade_counit d_no_recovery_ordered delta_coassoc recover_mu_map recover_fibre_exact)
lean_headlines_EchoLossVariance=(muUnitL muUnitR muAssoc muNatural muDegrade noRecoveryOrdered noAllGradeCounit dNoRecoveryOrdered deltaCoassoc recoverMuMap recoverFibreExact)

check_rocq() {
  local leg="$1" v="proofs/rocq/$1.v" out n_closed n_print h
  local -n heads="rocq_headlines_$1"
  if ! out="$(cd proofs/rocq && coqc -q "$leg.v" 2>&1)"; then
    printf '%s\n' "$out"
    printf 'Rocq leg %s: coqc failed\n' "$leg" >&2
    exit 1
  fi
  printf '%s\n' "$out"
  for h in "${heads[@]}"; do
    if ! grep -qx "Print Assumptions $h\." "$v"; then
      printf 'Rocq leg %s: no Print Assumptions for headline %s\n' "$leg" "$h" >&2
      exit 1
    fi
  done
  # Every Print Assumptions must close; any axiom fails the leg.
  n_closed="$(printf '%s\n' "$out" | grep -c '^Closed under the global context$' || true)"
  n_print="$(grep -c '^Print Assumptions' "$v")"
  if [ "$n_closed" -ne "$n_print" ]; then
    printf 'Rocq leg %s: %s of %s Print Assumptions closed\n' "$leg" "$n_closed" "$n_print" >&2
    exit 1
  fi
  printf 'Rocq leg %s: OK (%s headlines and %s checks in all, no axioms)\n' \
    "$leg" "${#heads[@]}" "$n_print"
}

check_lean() {
  local leg="$1" f="proofs/lean4/$1.lean" out n_free n_print h
  local -n heads="lean_headlines_$1"
  "$lean" --version
  if ! out="$("$lean" "$f" 2>&1)"; then
    printf '%s\n' "$out"
    printf 'Lean leg %s: lean failed\n' "$leg" >&2
    exit 1
  fi
  printf '%s\n' "$out"
  if printf '%s\n' "$out" | grep -qE 'error|warning|sorry|depends on axioms'; then
    printf 'Lean leg %s: error, warning, sorry or axiom reported\n' "$leg" >&2
    exit 1
  fi
  for h in "${heads[@]}"; do
    if ! printf '%s\n' "$out" | grep -qF "'$leg.$h' does not depend on any axioms"; then
      printf 'Lean leg %s: headline %s has no axiom-free #print axioms result\n' "$leg" "$h" >&2
      exit 1
    fi
  done
  n_free="$(printf '%s\n' "$out" | grep -c 'does not depend on any axioms' || true)"
  n_print="$(grep -c '^#print axioms' "$f")"
  if [ "$n_free" -ne "$n_print" ]; then
    printf 'Lean leg %s: %s of %s #print axioms axiom-free\n' "$leg" "$n_free" "$n_print" >&2
    exit 1
  fi
  printf 'Lean leg %s: OK (%s headlines and %s checks in all, no axioms)\n' \
    "$leg" "${#heads[@]}" "$n_print"
}

if [ "$want" = all ] || [ "$want" = rocq ]; then
  coqc --version
  for leg in "${legs[@]}"; do check_rocq "$leg"; done
  rm -f proofs/rocq/*.vo proofs/rocq/*.vok proofs/rocq/*.vos proofs/rocq/*.glob proofs/rocq/.*.aux
fi

if [ "$want" = all ] || [ "$want" = lean ]; then
  lean="${LEAN:?set LEAN to the lean binary}"
  for leg in "${legs[@]}"; do check_lean "$leg"; done
fi
