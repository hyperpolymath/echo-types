{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}

-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

-- Echo.Separation.MeasureLossyRefuted
--
-- `NotResourceInstance.measure-not-injective` is conditional: it assumes
-- the measure already agrees on two distinct echoes.  The unconditional
-- reading, "every measure on `Echo collapse tt` is lossy", is false.
-- This module settles it both ways:
--
--   * `not-every-measure-lossy` : the unconditional statement is
--     refuted (the identity measure identifies no two distinct echoes);
--   * `prop-measure-lossy`      : every measure into a target with at
--     most one element is lossy, with no agreement hypothesis;
--   * `lossy→not-injective`     : a lossy measure cannot be injective.
--
-- Scope: measures on the single fibre `Echo collapse tt` only.

module Echo.Separation.MeasureLossyRefuted where

open import Level using (Level)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)

open import Echo using (Echo)
open import EchoCharacteristic
  using (collapse; echo-true; echo-false; echo-true≢echo-false)
open import Echo.Separation.NotResourceInstance using (measure-not-injective)

-- A measure is lossy when it identifies two distinct echoes.
Lossy : ∀ {ℓ} {M : Set ℓ} → (Echo collapse tt → M) → Set ℓ
Lossy m =
  Σ (Echo collapse tt) (λ e₁ →
  Σ (Echo collapse tt) (λ e₂ →
    (m e₁ ≡ m e₂) × (e₁ ≢ e₂)))

Injective : ∀ {ℓ} {M : Set ℓ} → (Echo collapse tt → M) → Set ℓ
Injective m = ∀ e₁ e₂ → m e₁ ≡ m e₂ → e₁ ≡ e₂

-- Lossy and injective exclude each other.
lossy→not-injective : ∀ {ℓ} {M : Set ℓ} (m : Echo collapse tt → M) →
                      Lossy m → ¬ Injective m
lossy→not-injective m (e₁ , e₂ , eq , neq) inj = neq (inj e₁ e₂ eq)

-- The identity measure is injective, hence not lossy.
id-measure : Echo collapse tt → Echo collapse tt
id-measure e = e

id-measure-injective : Injective id-measure
id-measure-injective e₁ e₂ eq = eq

id-measure-not-lossy : ¬ Lossy id-measure
id-measure-not-lossy l = lossy→not-injective id-measure l id-measure-injective

-- Refutation: it is not the case that every measure is lossy.
not-every-measure-lossy :
  ¬ ((M : Set) (m : Echo collapse tt → M) → Lossy m)
not-every-measure-lossy all = id-measure-not-lossy (all (Echo collapse tt) id-measure)

-- Positive half: every measure into a target with at most one element
-- is lossy, with no agreement hypothesis.
prop-measure-lossy : ∀ {ℓ} {M : Set ℓ} → ((x y : M) → x ≡ y) →
                     (m : Echo collapse tt → M) → Lossy m
prop-measure-lossy isProp m =
  measure-not-injective m (isProp (m echo-true) (m echo-false))
