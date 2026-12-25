{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoLiftingUniqueness: unique diagonal fillers, first checked slice.
--
-- Records the lifting problem, the full type of fillers (a diagonal,
-- two triangle homotopies and their compatibility with the square),
-- and proves that type CONTRACTIBLE when the left map is the identity
-- and the right map is ANY map.  Function extensionality is an
-- explicit argument (`Funext`), never a postulate.
--
-- What this is and is not:
--
--   * Proved here: `filler-id-contractible`.  For l = id and r
--     arbitrary, every square has exactly one filler (contractible
--     filler type), given funext.
--   * NOT proved here: the same for an arbitrary equivalence l.  That
--     needs transport of the filler type along half-adjoint
--     equivalence data and is left open.
--   * Reading for the echo factorisation: the left leg
--     A → Σ B (Echo f) is an equivalence and the right leg is a
--     projection, and every map is such a projection up to that
--     equivalence.  So the system in view is the trivial
--     (equivalences, all maps) one.  This module settles its
--     identity-left-leg case only; the README's "WFS, not yet OFS"
--     note stays accurate for general equivalences.
------------------------------------------------------------------------

module EchoLiftingUniqueness where

open import Level                using (Level; _⊔_)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans)

private
  variable
    a b x y : Level

-- Dependent function extensionality at fixed levels, as a hypothesis.
Funext : (a b : Level) → Set (Level.suc (a ⊔ b))
Funext a b = {A : Set a} {B : A → Set b} {f g : (z : A) → B z}
           → (∀ z → f z ≡ g z) → f ≡ g

-- A commuting square  r ∘ u ~ v ∘ l.
record Square {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
              (l : A → B) (r : X → Y) : Set (a ⊔ b ⊔ x ⊔ y) where
  field
    top    : A → X
    bottom : B → Y
    commutes : ∀ z → r (top z) ≡ bottom (l z)

open Square public

-- A filler: diagonal, both triangles, and the coherence saying the
-- two triangles paste to the given square.
Filler : {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
         {l : A → B} {r : X → Y} → Square l r → Set (a ⊔ b ⊔ x ⊔ y)
Filler {A = A} {B} {X} {Y} {l} {r} s =
  Σ (B → X) λ d →
  Σ (∀ z → d (l z) ≡ top s z) λ H →
  Σ (∀ w → r (d w) ≡ bottom s w) λ K →
    ∀ z → trans (cong r (H z)) (commutes s z) ≡ K (l z)

isContr : ∀ {ℓ} → Set ℓ → Set ℓ
isContr T = Σ T λ c → ∀ t → c ≡ t

------------------------------------------------------------------------
-- Identity left leg.

module _ {A : Set a} {X : Set x} {Y : Set y} {r : X → Y}
         (s : Square (λ (z : A) → z) r) where

  -- The filler data at one point.
  Pt : A → Set (x ⊔ y)
  Pt z = Σ X λ p →
         Σ (p ≡ top s z) λ h →
         Σ (r p ≡ bottom s z) λ k →
           trans (cong r h) (commutes s z) ≡ k

  pt-centre : ∀ z → Pt z
  pt-centre z = top s z , refl , commutes s z , refl

  pt-contr : ∀ z (p : Pt z) → pt-centre z ≡ p
  pt-contr z (_ , refl , _ , refl) = refl

  to-pts : Filler s → ∀ z → Pt z
  to-pts (d , H , K , c) z = d z , H z , K z , c z

  from-pts : (∀ z → Pt z) → Filler s
  from-pts g = (λ z → proj₁ (g z))
             , (λ z → proj₁ (proj₂ (g z)))
             , (λ z → proj₁ (proj₂ (proj₂ (g z))))
             , (λ z → proj₂ (proj₂ (proj₂ (g z))))

  filler-id-centre : Filler s
  filler-id-centre = from-pts pt-centre

  -- Every square with identity left leg has exactly one filler.
  filler-id-contractible : Funext a (x ⊔ y) → isContr (Filler s)
  filler-id-contractible ext =
    filler-id-centre ,
    λ t → cong from-pts (ext (λ z → pt-contr z (to-pts t z)))
