{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module Echo.RecoveryExamples where

open import Echo.V1
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ; _≤_; s≤s)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

-- A public label and an independent private bit. The output discards both.
module Labels (n : ℕ) where
  Source : Set
  Source = Fin n × Bool

  erase : Source → ⊤
  erase _ = tt

  label : Source → Fin n
  label = proj₁

  recover-label : QueryRecovery erase label label
  recover-label = keep-query erase label

  safe-label : SafeSolution label erase label
  safe-label = safe→solution {f = erase} {q = label} {low = label}
    (λ _ _ _ → refl) (λ _ _ p → p)

  -- The bound is attained by recover-label for every n, including zero.
  optimal : ∀ {k} (r : Source → Fin k) → QueryRecovery erase r label → n ≤ k
  optimal r d = finite-query-bound {n = n} d
    (λ i → i , false) (λ p → p) tt (λ _ → refl)

module Two = Labels 2
open Two

one-symbol-impossible : (r : Source → Fin 1) → QueryRecovery erase r label → ⊥
one-symbol-impossible r d with optimal r d
... | s≤s ()

private
  x z : Source
  x = zero , true
  z = zero , false

  bit : Source → Bool
  bit = proj₂

  apart : true ≡ false → ⊥
  apart ()

-- Correct query recovery does not imply exact source recovery.
no-exact : ExactRecovery erase label → ⊥
no-exact d = apart (cong bit (recovery-separates d {x} {z} refl refl))

-- The two necessary conditions for safe recovery are independent.
unsafe-query : SafeSolution label erase bit → ⊥
unsafe-query s = apart (proj₂ (solution→safe {f = erase} {q = bit} {low = label} s) x z refl)

unsafe-output : SafeSolution label bit label → ⊥
unsafe-output s = apart (proj₁ (solution→safe {f = bit} {q = label} {low = label} s) x z refl)

-- If the output already answers the query, a singleton residue suffices.
-- In particular the least *joint* view need not minimise alphabet size.
reuse-output : QueryRecovery label erase label
reuse-output = record { answer = λ b _ → b ; correct = λ _ → refl }
