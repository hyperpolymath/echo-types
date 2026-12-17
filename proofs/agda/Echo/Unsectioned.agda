{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- Echo family: the unsectioned species (household name: Kenneth type).
-- Formal naming agreed 17/12/2026: "unsectioned echo type" is the
-- formal name; "receipt-pinned" names the remedy, not the type.
-- See docs/echo-family.adoc and GLOSSARY.adoc (Family of echo types).
-- You <-> HoTT bar, slice 1 (17/12/2026): echo = fibre, made general.
--
-- The climbing-frame bar claimed: Jonathan's echo type is HoTT's
-- fibre of a projection.  This module proves the general shape,
-- then instantiates it at the unsectioned (Kenneth) projection (hand x attention,
-- payload forgotten).  No library imports, no postulates.
--
-- Ladder (see LADDER.md for grading):
--   Rung 1  projection / fibre definition; total space recovers A.
--   Rung 2  no-section: two fibre points differing in g => no decoder.
--   Rung 3  partial section: decoder exists exactly on warranted y.
--   Rung 4  receipt = pinned fibre point; transport along base path
--           preserves the pinned payload; drift stays in the fibre.

module Echo.Unsectioned where

------------------------------------------------------------------------
-- Foundations (local, as in Kenneth.agda / LadderKCut.agda)
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

open Σ public

infixr 4 _,_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Bool : Set where
  true false : Bool

true≢false : ¬ (true ≡ false)
true≢false ()

------------------------------------------------------------------------
-- Rung 1: projection, fibre, total space
------------------------------------------------------------------------

-- Echo fibre of f over y: everything f forgets, with receipts
-- (the equality f x ≡ y is the receipt that x really lies over y).
Echo : {A B : Set} → (A → B) → B → Set
Echo {A} f y = Σ A λ x → f x ≡ y

-- The total space of the fibres is A again: forgetting then
-- remembering-with-receipt loses nothing.  Pointwise inverses
-- (no function extensionality assumed, so stated pointwise).
toTotal : ∀ {A B} (f : A → B) → A → Σ B (Echo f)
toTotal f x = f x , (x , refl)

fromTotal : ∀ {A B} (f : A → B) → Σ B (Echo f) → A
fromTotal f (_ , (x , _)) = x

total-roundtrip₁ : ∀ {A B} (f : A → B) (x : A) →
                   fromTotal f (toTotal f x) ≡ x
total-roundtrip₁ f x = refl

-- The other composite: (y , x , p) maps to (f x , x , refl);
-- equal as a pair once p is used.  Stated as: same x, and the
-- base points agree via p.  (Full Σ-equality would need the
-- equality of the receipt components; with --without-K and no
-- funext we do not smuggle it.)
total-roundtrip₂ : ∀ {A B} (f : A → B) (t : Σ B (Echo f)) →
                   (fromTotal f (toTotal f (fromTotal f t)) ≡ fromTotal f t)
                   × (fst (toTotal f (fromTotal f t)) ≡ fst t)
total-roundtrip₂ f (y , (x , p)) = refl , p

-- A section of f is exactly a choice of fibre point over each y:
-- "always-correct decoder back" = "pinned receipt everywhere".
Section : {A B : Set} → (A → B) → Set
Section {A} {B} f = Σ (B → A) λ s → ∀ y → f (s y) ≡ y

section→choice : ∀ {A B} {f : A → B} → Section f → ∀ y → Echo f y
section→choice (s , sec) y = s y , sec y

choice→section : ∀ {A B} {f : A → B} → (∀ y → Echo f y) → Section f
choice→section c = (λ y → fst (c y)) , (λ y → snd (c y))

------------------------------------------------------------------------
-- Rung 2: no-section theorem (general form of no-warrant-from-hand)
------------------------------------------------------------------------

-- If one fibre contains two points that g tells apart, no decoder
-- from the projection can recover g.  This is the whole Kenneth
-- phenomenon, stated for any projection and any forgotten quantity.
no-decoder :
  ∀ {A B C : Set} (f : A → B) (g : A → C) {y : B}
    (e₁ e₂ : Echo f y) → ¬ (g (fst e₁) ≡ g (fst e₂)) →
    ¬ Σ (B → C) (λ decode → ∀ x → decode (f x) ≡ g x)
no-decoder f g (x₁ , p₁) (x₂ , p₂) differ (decode , correct) =
  differ (trans (sym (trans (cong decode (sym p₁)) (correct x₁)))
                (trans (cong decode (sym p₂)) (correct x₂)))

-- Corollary shape: a section would give such a decoder for g = id
-- composed... stated directly: if a fibre has two distinct points,
-- f has no section that is also a retraction on those points.
-- (Plain section existence is rung-1 choice; what fails here is
-- recovery of the original point, which is the warrant claim.)
no-recovery :
  ∀ {A B : Set} (f : A → B) {y : B}
    (e₁ e₂ : Echo f y) → ¬ (fst e₁ ≡ fst e₂) →
    ¬ Σ (B → A) (λ decode → ∀ x → decode (f x) ≡ x)
no-recovery f e₁ e₂ differ = no-decoder f (λ x → x) e₁ e₂ differ

------------------------------------------------------------------------
-- Rung 3: partial section; its domain is the warrant
------------------------------------------------------------------------

-- A warrant for g at y: a pinned fibre point whose g-value every
-- other point of the fibre agrees with.  Where a warrant exists,
-- decoding is sound; the domain of the partial section is exactly
-- the warranted part of the base.  (Converse -- sound decode at y
-- gives a warrant -- needs a fibre point to start from; see
-- warrant-from-decode below, which makes that hypothesis explicit.)
Warrant : ∀ {A B C : Set} → (A → B) → (A → C) → B → Set
Warrant {A} f g y =
  Σ A λ x → (f x ≡ y) × (∀ x' → f x' ≡ y → g x' ≡ g x)

warranted-value : ∀ {A B C} {f : A → B} (g : A → C) {y} →
                  Warrant f g y → C
warranted-value g (x , _) = g x

-- Soundness: the warranted value is the g-value of *every* point
-- over y, so decoding on the warranted domain cannot be wrong.
warrant-sound : ∀ {A B C} {f : A → B} (g : A → C) {y}
                (w : Warrant f g y) (x' : A) → f x' ≡ y →
                g x' ≡ warranted-value g w
warrant-sound g (x , (_ , agree)) x' p = agree x' p

-- The partial section itself: defined on Σ B (Warrant f g),
-- landing back in A (the pinned point), projecting to y.
partial-section : ∀ {A B C} {f : A → B} {g : A → C} →
                  Σ B (Warrant f g) → A
partial-section (_ , (x , _)) = x

partial-section-projects :
  ∀ {A B C} {f : A → B} {g : A → C} (t : Σ B (Warrant f g)) →
  f (partial-section t) ≡ fst t
partial-section-projects (_ , (x , (p , _))) = p

-- Converse, with hypothesis explicit: a decoder correct at every
-- point over y, plus one known fibre point, yields a warrant.
-- Without a fibre point there is nothing to pin; that gap is real
-- (empty fibre = claim about a standpoint nobody occupies).
warrant-from-decode :
  ∀ {A B C} {f : A → B} (g : A → C) {y : B}
    (decode : B → C) → (∀ x → f x ≡ y → decode y ≡ g x) →
    Echo f y → Warrant f g y
warrant-from-decode g decode correct (x , p) =
  x , (p , λ x' p' → trans (sym (correct x' p')) (correct x p))

------------------------------------------------------------------------
-- Rung 4: receipt = pinned fibre point; transport; drift
------------------------------------------------------------------------

-- A receipt over y is a chosen point of the fibre: avec fibre,
-- pinned.  Transport along a path in the base (attention arriving,
-- standpoint shifting) carries the receipt; the pinned point --
-- hence its payload -- does not move.  Only the receipt's equality
-- component is rewritten.  This is the formal content of "pin at
-- raise, deliver the pinned payload at acknowledgement".
Receipt : ∀ {A B : Set} → (A → B) → B → Set
Receipt f y = Echo f y

transport-receipt : ∀ {A B} {f : A → B} {y y' : B} →
                    y ≡ y' → Receipt f y → Receipt f y'
transport-receipt p (x , q) = x , trans q p

transport-preserves-point :
  ∀ {A B} {f : A → B} {y y' : B} (p : y ≡ y') (r : Receipt f y) →
  fst (transport-receipt p r) ≡ fst r
transport-preserves-point p (x , q) = refl

transport-preserves-value :
  ∀ {A B C} {f : A → B} (g : A → C) {y y' : B}
  (p : y ≡ y') (r : Receipt f y) →
  g (fst (transport-receipt p r)) ≡ g (fst r)
transport-preserves-value g p (x , q) = refl

-- Drift, formally: two receipts over the *same* base point with
-- different values.  A path in the base cannot turn one into the
-- other (transport preserves the point); drift is movement inside
-- the fibre, invisible from the base.  Hence no base-side decoder
-- (rung 2) and no transport trick repairs an unpinned hand.
drift-not-transport :
  ∀ {A B C} {f : A → B} (g : A → C) {y : B}
    (r₁ r₂ : Receipt f y) → ¬ (g (fst r₁) ≡ g (fst r₂)) →
    ¬ Σ (y ≡ y) (λ p → g (fst (transport-receipt p r₁)) ≡ g (fst r₂))
drift-not-transport g r₁ r₂ differ (p , eq) =
  differ (trans (sym (transport-preserves-value g p r₁)) eq)

------------------------------------------------------------------------
-- Instantiation: the unsectioned (Kenneth) projection
------------------------------------------------------------------------

data Hand : Set where
  down up : Hand

data Attention : Set where
  elsewhere attending : Attention

data Payload (A : Set) : Set where
  absent  : Payload A
  present : A → Payload A

record State (A : Set) : Set where
  constructor mkState
  field
    hand      : Hand
    attention : Attention
    payload   : Payload A

open State public

viewJ : ∀ {A} → State A → Hand × Attention
viewJ s = hand s , attention s

present-not-absent : ¬ (present true ≡ absent)
present-not-absent ()

-- Rung 2 at the Kenneth cut: no decoder from hand x attention to
-- payload.  (Same statement as Kenneth.agda no-warrant-from-hand,
-- now as a corollary of the general theorem.)
kenneth-no-decoder :
  ¬ Σ (Hand × Attention → Payload Bool)
      (λ decode → ∀ s → decode (viewJ s) ≡ payload s)
kenneth-no-decoder =
  no-decoder viewJ payload
    (mkState up attending (present true) , refl)
    (mkState up attending absent , refl)
    present-not-absent

-- Rung 4 at the Kenneth cut, honestly: Hand x Attention is a
-- discrete base, so (up , elsewhere) ≡ (up , attending) has no
-- inhabitant and equality-transport alone cannot model attention
-- arriving.  Choreographic transport needs paths in the base to
-- be steps, not identities.  Minimal form: an explicit attend
-- step on receipts, payload preserved by construction.  The
-- general equality-transport above is the version that applies
-- when the base is a genuine standpoint space with paths.
data AttendStep : (Hand × Attention) → (Hand × Attention) → Set where
  attend : ∀ {h} → AttendStep (h , elsewhere) (h , attending)

transport-attend :
  ∀ {h} → Receipt (viewJ {Bool}) (h , elsewhere) →
  Receipt (viewJ {Bool}) (h , attending)
transport-attend {h} (s , _) = mkState h attending (payload s) , refl

transport-attend-preserves :
  ∀ {h} (r : Receipt (viewJ {Bool}) (h , elsewhere)) →
  payload (fst (transport-attend r)) ≡ payload (fst r)
transport-attend-preserves (s , _) = refl

-- What is NOT proved here (sketch rungs, see LADDER.md):
--  * equivalence of types in the HoTT sense (needs funext /
--    univalence, deliberately not assumed);
--  * fibre as homotopy fibre (path-space version of Echo);
--  * Martens / Grothendieck bars (separate design bridges).
