{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}

-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

-- The universal-property remark in `EchoObservationalEquivalence`,
-- settled for the linear/affine instance.
--
-- That module says "mode-indexed equality is the coarsest equality
-- refined by all weakening maps" and marks it not proved.  Read
-- literally for the two-mode instance, it is false:
--
--   * `coarsest-reading-refuted` : the all-true family is reflexive and
--     respected by `weaken`, yet it is not contained in `_≡m_`
--     (it relates `echo-true` and `echo-false` at linear).
--
-- What does hold, and pins `_≡m_` on each mode:
--
--   * `≡m-finest-at-linear`   : at linear, `_≡m_` is contained in every
--     reflexive family (it is the finest reflexive relation there);
--   * `≡m-coarsest-at-affine` : at affine, every family is contained in
--     `_≡m_` (it is the coarsest relation there).
--
-- Scope: the two modes of `EchoLinear` only.  Nothing is claimed about
-- the abstract `DecorationStructure`.

module EchoObservationalEquivalenceUniversal where

open import EchoCharacteristic  using (echo-true; echo-false; echo-true≢echo-false)
open import EchoLinear          using (Mode; linear; affine; LEcho; weaken)
open import EchoObservationalEquivalence using (_≡m_; weaken-preserves-≡m)

open import Data.Unit.Base      using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary    using (¬_)

-- A family of relations, one per mode.
ModeRel : Set₁
ModeRel = (m : Mode) → LEcho m → LEcho m → Set

Reflexive : ModeRel → Set
Reflexive R = (m : Mode) (e : LEcho m) → R m e e

WeakenRespecting : ModeRel → Set
WeakenRespecting R =
  (e₁ e₂ : LEcho linear) → R linear e₁ e₂ → R affine (weaken e₁) (weaken e₂)

-- `_≡m_` as a family; it is reflexive and respected by `weaken`.
≡m-rel : ModeRel
≡m-rel m e₁ e₂ = _≡m_ {m} e₁ e₂

≡m-rel-weaken : WeakenRespecting ≡m-rel
≡m-rel-weaken = weaken-preserves-≡m

-- At linear, `_≡m_` is the finest reflexive relation.
≡m-finest-at-linear :
  (R : ModeRel) → Reflexive R →
  (e₁ e₂ : LEcho linear) → _≡m_ {linear} e₁ e₂ → R linear e₁ e₂
≡m-finest-at-linear R r e₁ .e₁ refl = r linear e₁

-- At affine, `_≡m_` is the coarsest relation.
≡m-coarsest-at-affine :
  (R : ModeRel) (e₁ e₂ : LEcho affine) → R affine e₁ e₂ → _≡m_ {affine} e₁ e₂
≡m-coarsest-at-affine _ _ _ _ = tt

-- The all-true family.
Total : ModeRel
Total _ _ _ = ⊤

Total-reflexive : Reflexive Total
Total-reflexive _ _ = tt

Total-weaken : WeakenRespecting Total
Total-weaken _ _ _ = tt

-- Refutation of the literal "coarsest" reading: not every reflexive,
-- weaken-respecting family is contained in `_≡m_`.
coarsest-reading-refuted :
  ¬ ((R : ModeRel) → Reflexive R → WeakenRespecting R →
     (m : Mode) (e₁ e₂ : LEcho m) → R m e₁ e₂ → _≡m_ {m} e₁ e₂)
coarsest-reading-refuted h =
  echo-true≢echo-false
    (h Total Total-reflexive Total-weaken linear echo-true echo-false tt)
