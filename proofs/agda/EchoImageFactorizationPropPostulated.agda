{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

-- Compatibility module for the image-factorisation demo. The historical
-- module name is retained. Callers supply the four truncation operations
-- together as a TruncInterface at the common level of A and B.
-- See EchoImageFactorizationPropCubical for the separate HIT construction.

module EchoImageFactorizationPropPostulated where

open import EchoImageFactorizationProp using (TruncInterface; module ImageProp)
open import Level using (Level)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_)

private variable
  ℓ : Level

module ImagePropPostulated
  {A B : Set ℓ} (T : TruncInterface ℓ) (f : A → B) where
  open ImageProp T f public

prop-factor-right-injective-demo :
  ∀ {A B : Set ℓ} (T : TruncInterface ℓ) (f : A → B)
    {z₁ z₂ : ImagePropPostulated.Image-prop T f}
  → ImagePropPostulated.prop-factor-right T f z₁
    ≡ ImagePropPostulated.prop-factor-right T f z₂
  → z₁ ≡ z₂
prop-factor-right-injective-demo T f =
  ImagePropPostulated.prop-factor-right-injective T f

prop-factor-left-mere-surjective-demo :
  ∀ {A B : Set ℓ} (T : TruncInterface ℓ) (f : A → B)
    (z : ImagePropPostulated.Image-prop T f)
  → TruncInterface.Trunc T (Σ A λ a → ImagePropPostulated.prop-factor-left T f a ≡ z)
prop-factor-left-mere-surjective-demo T f =
  ImagePropPostulated.prop-factor-left-mere-surjective T f
