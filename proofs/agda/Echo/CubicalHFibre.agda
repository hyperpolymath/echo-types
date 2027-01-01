{-# OPTIONS --safe --without-K --cubical #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Lane: full cubical (Path/hcomp used; Glue/univalence not invoked).
-- Agda 2.7.0.1 selects this lane with --cubical.
-- Rung 7, genuine cubical instance (17/12/2026): homotopy fibre
-- with cubical Path receipts.  Separate module because Path is
-- not available under --cubical-compatible; that boundary is the
-- point.  No postulates: funext/univalence are theorems for Path
-- in cubical Agda, but this module does not import or invoke
-- them. Both total-space round trips are direct paths.

module Echo.CubicalHFibre where

open import Agda.Builtin.Cubical.Path
  using (PathP; _≡_)
open import Agda.Primitive.Cubical
  using (i0; i1; primIMin)
  renaming (primHComp to hcomp)

refl : ∀ {A : Set} {x : A} → x ≡ x
refl {x = x} = λ _ → x

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

open Σ public

-- Homotopy fibre: receipt is a path f x ≡ y in the cubical sense
-- (a line in B). We do not assume uniqueness of paths.
HFibre : ∀ {A B : Set} → (A → B) → B → Set
HFibre {A} f y = Σ A λ x → f x ≡ y

-- Pinned receipt transport along a path in the base: point fixed,
-- path component composed by hcomp along the line.
h-transport :
  ∀ {A B : Set} {f : A → B} {y y' : B} →
  y ≡ y' → HFibre f y → HFibre f y'
h-transport {f = f} p (x , q) =
  x , λ i → hcomp (λ j → λ { (i = i0) → f x
                             ; (i = i1) → p j })
                   (q i)

h-transport-preserves-point :
  ∀ {A B : Set} {f : A → B} {y y' : B}
    (p : y ≡ y') (e : HFibre f y) →
  fst (h-transport p e) ≡ fst e
h-transport-preserves-point p (x , q) = refl

-- Total space maps as in slice 1. No equality of types is asserted.
toTotalH : ∀ {A B : Set} (f : A → B) → A → Σ B (HFibre f)
toTotalH f x = f x , (x , refl)

fromTotalH : ∀ {A B : Set} (f : A → B) → Σ B (HFibre f) → A
fromTotalH f (_ , (x , _)) = x

totalH-roundtrip₁ :
  ∀ {A B : Set} (f : A → B) (x : A) →
  fromTotalH f (toTotalH f x) ≡ x
totalH-roundtrip₁ f x = refl

-- At i0 the prefix is the constant path at f x. At i1 it is p itself.
-- Along the way its endpoint is p i, precisely the first component.
totalH-roundtrip₂ :
  ∀ {A B : Set} (f : A → B) (t : Σ B (HFibre f)) →
  toTotalH f (fromTotalH f t) ≡ t
totalH-roundtrip₂ f (y , (x , p)) i =
  p i , (x , λ j → p (primIMin i j))
