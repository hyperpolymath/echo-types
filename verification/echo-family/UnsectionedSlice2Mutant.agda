{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- Negative control: must fail; not wired into All.agda.
-- The hosted negative check isolates each rung so that the first
-- rejection cannot hide an accepted claim later in this file.
module UnsectionedSlice2Mutant where

open import Echo.Unsectioned
open import Echo.UnsectionedSlice2

-- Rung 5 mutant: Kenneth fibre is a proposition (false).
mutant5 : isProp (Echo (viewJ {Bool}) (up , attending))
mutant5 _ _ = refl  -- expected type error

-- Rung 6 mutant: viewJ has a quasi-inverse decoder recovering
-- payload state (false; unsectioned echo).
mutant6 : QInv (viewJ {Bool})
mutant6 = record
  { inv = λ _ → mkState up attending absent
  ; η = λ _ → refl  -- expected type error
  ; ε = λ _ → refl
  }

-- Rung 7 mutant: homotopy-fibre decoder for Kenneth payload
-- up to equality (false).
mutant7 :
  Σ (Hand × Attention → Payload Bool)
    (λ decode → ∀ s → decode (viewJ s) ≡ payload s)
mutant7 = (λ _ → absent) , λ _ → refl  -- expected type error
