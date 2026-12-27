{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module RecoveryClient where

-- Compiled outside the checkout with just "depend: echo-types".
open import Echo.V1
import EchoCNOBridge
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

erase : Bool × Bool → ⊤
erase _ = tt

label : Bool × Bool → Bool
label = proj₁

example : Echo erase tt
example = echo-intro erase (true , false)

decoder : QueryRecovery erase label label
decoder = keep-query erase label

computed : QueryRecovery.answer decoder tt true ≡ true
computed = refl

minimal : Factors (view erase label) (view erase label)
minimal = least-view decoder

policy : Safe label (view erase label)
policy = safe-canonical {f = erase} {q = label} {low = label}
  (λ _ _ _ → refl) (λ _ _ p → p)
