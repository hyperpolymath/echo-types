{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- NEGATIVE CONTROL: this file must FAIL to typecheck.
-- It claims a decoder from hand x attention to payload exists
-- (the theatre version: "hand up, so the payload is recoverable").
-- If this ever passes, the unsectioned no-decoder rung is broken.
-- Deliberately NOT wired into All.agda.
module UnsectionedMutant where

open import Echo.Unsectioned

mutant-decoder :
  Σ (Hand × Attention → Payload Bool)
    (λ decode → ∀ s → decode (viewJ s) ≡ payload s)
mutant-decoder = (λ _ → absent) , λ s → refl  -- expected type error
