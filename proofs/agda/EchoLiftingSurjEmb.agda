{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoLiftingSurjEmb: (mere surjections, embeddings) lift.
--
-- Truncation is the `TruncInterface` argument of
-- `EchoImageFactorizationProp`; nothing is postulated and no funext
-- is used.  All four types live in one universe, as that interface
-- requires.
--
-- Proved:
--   * `surj-emb-filler`: if every fibre of l is merely inhabited and
--     every fibre of r is a proposition, each square has a filler
--     (diagonal, both triangles, coherence).
--   * `surj-emb-diagonal-unique`: the diagonal of ANY filler agrees
--     pointwise with that one.
--   * `image-left-*`, `image-right-*`: both, for the left and
--     right legs of the (-1)-truncated image factorisation.
--
-- NOT proved: contractibility of the whole `Filler` type (that would
-- need funext and uniqueness of the triangle data too).
------------------------------------------------------------------------

module EchoLiftingSurjEmb where

open import Echo                        using (Echo)
open import EchoImageFactorizationProp  using (TruncInterface; module ImageProp)
open import EchoLiftingUniqueness       using (Square; top; bottom; commutes;
                                               Filler)

open import Level                using (Level)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans)

-- Every fibre is a proposition.
PropFibres : ∀ {ℓ} {X Y : Set ℓ} → (X → Y) → Set ℓ
PropFibres {Y = Y} r = (v : Y) (p q : Echo r v) → p ≡ q

module SurjEmb {ℓ : Level} (T : TruncInterface ℓ)
               {A B X Y : Set ℓ} {l : A → B} {r : X → Y}
               (surj : ∀ w → TruncInterface.Trunc T (Echo l w))
               (emb  : PropFibres r)
               (s : Square l r) where
  open TruncInterface T

  private
    fib : ∀ w → Echo r (bottom s w)
    fib w = rec (emb (bottom s w)) from-pre (surj w)
      where
      from-pre : Echo l w → Echo r (bottom s w)
      from-pre (z , p) = top s z , trans (commutes s z) (cong (bottom s) p)

    paste : ∀ {v} {p q : Echo r v} (e : p ≡ q)
          → trans (cong r (cong proj₁ e)) (proj₂ q) ≡ proj₂ p
    paste refl = refl

    at-l : ∀ z → fib (l z) ≡ (top s z , commutes s z)
    at-l z = emb (bottom s (l z)) (fib (l z)) (top s z , commutes s z)

  surj-emb-filler : Filler s
  surj-emb-filler =
      (λ w → proj₁ (fib w))
    , (λ z → cong proj₁ (at-l z))
    , (λ w → proj₂ (fib w))
    , (λ z → paste (at-l z))

  surj-emb-diagonal-unique :
    (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ surj-emb-filler w
  surj-emb-diagonal-unique (d , _ , K , _) w =
    cong proj₁ (emb (bottom s w) (d w , K w) (fib w))

------------------------------------------------------------------------
-- The (-1)-truncated image factorisation.

module _ {ℓ : Level} (T : TruncInterface ℓ) {A B : Set ℓ} (f : A → B) where
  open TruncInterface T
  open ImageProp T f

  right-prop-fibres : PropFibres prop-factor-right
  right-prop-fibres v ((_ , t) , refl) ((_ , t′) , refl) =
    cong (λ u → (v , u) , refl) (is-prop t t′)

  -- The left leg lifts against every map with propositional fibres.
  module _ {X Y : Set ℓ} {r : X → Y} (emb : PropFibres r)
           (s : Square prop-factor-left r) where
    image-left-filler : Filler s
    image-left-filler =
      SurjEmb.surj-emb-filler T prop-factor-left-mere-surjective emb s

    image-left-diagonal-unique :
      (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ image-left-filler w
    image-left-diagonal-unique =
      SurjEmb.surj-emb-diagonal-unique T prop-factor-left-mere-surjective emb s

  -- Every merely surjective map lifts against the right leg.
  module _ {C D : Set ℓ} {l : C → D} (surj : ∀ w → Trunc (Echo l w))
           (s : Square l prop-factor-right) where
    image-right-filler : Filler s
    image-right-filler = SurjEmb.surj-emb-filler T surj right-prop-fibres s

    image-right-diagonal-unique :
      (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ image-right-filler w
    image-right-diagonal-unique =
      SurjEmb.surj-emb-diagonal-unique T surj right-prop-fibres s
