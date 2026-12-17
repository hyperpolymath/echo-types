{-# OPTIONS --safe --without-K --cubical=full #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Lane: full cubical (Path/hcomp used; Glue/univalence not invoked). Receipt: agda --safe --without-K --cubical=full -W error
-- Rung 7, genuine cubical instance (17/12/2026): homotopy fibre
-- with cubical Path receipts.  Separate module because Path is
-- not available under --cubical-compatible; that boundary is the
-- point.  No postulates: funext/univalence are theorems for Path
-- in cubical Agda, but this module does not import or invoke
-- them -- it only defines the fibre and its pinned transport.

module Echo.CubicalHFibre where

open import Agda.Builtin.Cubical.Path
  using (PathP; _≡_)
open import Agda.Primitive.Cubical
  using (Partial; i0; i1)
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
-- (a line in B), carrying higher structure the inductive ≡ of
-- slice 1 cannot see.
HFibre : ∀ {A B : Set} → (A → B) → B → Set
HFibre {A} f y = Σ A λ x → f x ≡ y

-- Pinned receipt transport along a path in the base: point fixed,
-- path component composed by transp along the line.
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

-- Total space maps, as slice 1; equivalence upgrade in cubical
-- land is where Glue/univalence theorems would be spent, and is
-- deliberately not invoked here.
toTotalH : ∀ {A B : Set} (f : A → B) → A → Σ B (HFibre f)
toTotalH f x = f x , (x , refl)

fromTotalH : ∀ {A B : Set} (f : A → B) → Σ B (HFibre f) → A
fromTotalH f (_ , (x , _)) = x

totalH-roundtrip₁ :
  ∀ {A B : Set} (f : A → B) (x : A) →
  fromTotalH f (toTotalH f x) ≡ x
totalH-roundtrip₁ f x = refl
