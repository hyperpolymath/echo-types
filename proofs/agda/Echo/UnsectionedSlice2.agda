{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Lane: echo core / compatible (standards PROOF-POLICY §2.1). Receipt: agda --safe --without-K --cubical-compatible -W error
-- You <-> HoTT bar, slice 2 (17/12/2026), rungs in Jonathan's order:
--   Rung 5  warrant-as-truncation
--   Rung 6  HoTT equivalence A ≃ Σ y, Echo f y, price explicit
--   Rung 7  homotopy fibre (path-space version, abstract + ≡ instance)
-- Naming: unsectioned echo type (formal; Kenneth type household),
-- receipt-pinned = remedy, not the type.  No postulates in this
-- module: funext/univalence appear only as explicit hypotheses.

module Echo.UnsectionedSlice2 where

open import Echo.Unsectioned

------------------------------------------------------------------------
-- Rung 5: warrant-as-truncation
------------------------------------------------------------------------

-- Truncation levels, book-HoTT definitions.
isContr : Set → Set
isContr A = Σ A λ c → ∀ (x : A) → c ≡ x

isProp : Set → Set
isProp A = ∀ (x y : A) → x ≡ y

isSet : Set → Set
isSet A = ∀ (x y : A) → isProp (x ≡ y)

-- A contractible type is a proposition (centre mediates).
contr→prop : ∀ {A} → isContr A → isProp A
contr→prop (c , contract) x y =
  trans (sym (contract x)) (contract y)

-- Main rung: if the echo fibre over y is a proposition, then any
-- known fibre point warrants every forgotten quantity g at y.
-- Truncation of the fibre is exactly "observation cannot tell
-- fibre points apart", so decoding there cannot be wrong.
-- The fibre-point hypothesis stays explicit: a proposition may be
-- empty (standpoint nobody occupies), and empty warrants nothing.
prop-fibre→warrant :
  ∀ {A B C : Set} (f : A → B) (g : A → C) {y : B} →
  isProp (Echo f y) → Echo f y → Warrant f g y
prop-fibre→warrant f g prop (x , p) =
  x , (p , λ x' p' → cong (λ e → g (fst e)) (prop (x' , p') (x , p)))

-- Contractible fibre: centre supplied, so warrant for every g
-- with no extra hypothesis.
contr-fibre→warrant :
  ∀ {A B C : Set} (f : A → B) (g : A → C) {y : B} →
  isContr (Echo f y) → Warrant f g y
contr-fibre→warrant f g (centre , contract) =
  prop-fibre→warrant f g (contr→prop (centre , contract)) centre

-- Converse, pointwise form: a warrant for g = identity at y says
-- every fibre point has the same underlying point as the pinned
-- one.  (Full isProp (Echo f y) would also need equality of the
-- receipt components -- equality of paths -- which is exactly the
-- higher structure rung 7 is about; not smuggled here.)
warrant-id-agree :
  ∀ {A B : Set} (f : A → B) {y : B} (w : Warrant f (λ x → x) y)
    (e₁ e₂ : Echo f y) → fst e₁ ≡ fst e₂
warrant-id-agree f (x , (_ , agree)) (x₁ , p₁) (x₂ , p₂) =
  trans (agree x₁ p₁) (sym (agree x₂ p₂))

-- Kenneth fibre is NOT a proposition: present vs absent over
-- (up , attending) are distinct fibre points.  Hence rung 5 does
-- not rescue the unsectioned echo; pinning is still required.
kenneth-fibre-not-prop :
  ¬ isProp (Echo (viewJ {Bool}) (up , attending))
kenneth-fibre-not-prop prop =
  present-not-absent
    (cong (λ e → payload (fst e))
      (prop (mkState up attending (present true) , refl)
            (mkState up attending absent , refl)))

------------------------------------------------------------------------
-- Rung 6: equivalence A ≃ Σ y, Echo f y -- with the price explicit
------------------------------------------------------------------------

-- Quasi-inverse data (pointwise homotopies).  This much is free:
-- no funext, no univalence.  Price, stated plainly below: qinv
-- data is not a proposition and does not by itself give an
-- identity of types; upgrading to HoTT isEquiv (contractible
-- fibres) / univalence is where funext/univalence are spent.
record QInv {A B : Set} (f : A → B) : Set where
  field
    inv   : B → A
    η     : ∀ x → inv (f x) ≡ x
    ε     : ∀ y → f (inv y) ≡ y

open QInv public

-- The total-space map is a quasi-inverse equivalence, pointwise.
-- ε needs induction on the receipt p : f x ≡ y -- the receipt is
-- what makes the roundtrip an identity, not just a projection.
total-qinv : ∀ {A B : Set} (f : A → B) → QInv (toTotal f)
total-qinv f = record
  { inv = fromTotal f
  ; η   = λ x → refl
  ; ε   = λ { (y , (x , refl)) → refl }
  }

-- HoTT isEquiv, for reference: every fibre contractible.  Note
-- isEquiv f is itself a statement about echo fibres.
isEquiv : ∀ {A B : Set} → (A → B) → Set
isEquiv f = ∀ y → isContr (Echo f y)

-- The price, as explicit hypotheses (parameters, not postulates):
-- function extensionality upgrades pointwise homotopies to
-- equalities of functions...
FunExt : Set₁
FunExt = ∀ {A B : Set} {h k : A → B} → (∀ x → h x ≡ k x) → h ≡ k

total-functions-equal :
  FunExt → ∀ {A B : Set} (f : A → B) →
  (λ t → toTotal f (fromTotal f t)) ≡ (λ t → t)
total-functions-equal funext f =
  funext (ε (total-qinv f))

-- ...and univalence (here: the ua direction as a hypothesis)
-- upgrades equivalence data to an identity of types.  Without
-- paying this, A and Σ y, Echo f y are equivalent, not equal,
-- and transport between them is the explicit maps above.
data _≡₁_ (X : Set) : Set → Set₁ where
  refl₁ : X ≡₁ X

Ua : Set₁
Ua = ∀ {A B : Set} (f : A → B) → QInv f → A ≡₁ B

total-types-equal :
  Ua → ∀ {A B : Set} (f : A → B) → A ≡₁ Σ B (Echo f)
total-types-equal ua f = ua (toTotal f) (total-qinv f)

-- What rung 6 does NOT claim: that QInv = isEquiv in general
-- (false without coherence/funext -- qinv is not well-behaved),
-- or that ua/FunExt hold in this module.  They are hypotheses a
-- cubical model discharges (funext and univalence are theorems
-- for Path), a book-HoTT model postulates, and this safe core
-- merely prices.

------------------------------------------------------------------------
-- Rung 7: homotopy fibre
------------------------------------------------------------------------

-- Abstract path structure on the base: paths with refl/sym/trans
-- and congruence.  The homotopy fibre replaces the receipt
-- f x ≡ y by a path f x ~ y; rung 2's decoder statement becomes
-- recovery up to path.  Instantiating ~ := ≡ recovers slice 1;
-- instantiating ~ := cubical Path gives the genuine homotopy
-- fibre (separate cubical module; Path is not available under
-- --cubical-compatible, and that boundary is stated, not hidden).
record PathStructure (B : Set) : Set₁ where
  field
    Rel   : B → B → Set
    refl~ : ∀ {y} → Rel y y
    sym~  : ∀ {y y'} → Rel y y' → Rel y' y
    trans~ : ∀ {y y' y''} → Rel y y' → Rel y' y'' → Rel y y''

-- Homotopy fibre relative to a path structure on B, with the
-- forgotten quantity valued in C carrying its own path structure.
HFibre : ∀ {A B : Set} → PathStructure B → (A → B) → B → Set
HFibre P f y = Σ _ λ x → PathStructure.Rel P (f x) y

-- No-decoder, up to path: two homotopy-fibre points whose
-- g-values are not path-equal => no decoder recovering g up to
-- path.  Same proof shape as rung 2; paths replace equalities.
-- Congruence of a map between path structures, as explicit
-- hypothesis (it is structure on the map, not on either end).
Cong~ : ∀ {B C : Set} → PathStructure B → PathStructure C →
        (B → C) → Set
Cong~ PB PC h =
  ∀ {y y'} → PathStructure.Rel PB y y' →
  PathStructure.Rel PC (h y) (h y')

h-no-decoder :
  ∀ {A B C : Set} (PB : PathStructure B) (PC : PathStructure C)
    (cong-decode : ∀ (decode : B → C) → Cong~ PB PC decode)
    (f : A → B) (g : A → C) {y : B}
    (e₁ e₂ : HFibre PB f y) →
    ¬ (PathStructure.Rel PC (g (fst e₁)) (g (fst e₂))) →
    ¬ Σ (B → C) (λ decode →
        ∀ x → PathStructure.Rel PC (decode (f x)) (g x))
h-no-decoder PB PC cong-decode f g (x₁ , p₁) (x₂ , p₂) differ (decode , correct) =
  differ
    (PathStructure.trans~ PC
      (PathStructure.sym~ PC
        (PathStructure.trans~ PC
          (cong-decode decode (PathStructure.sym~ PB p₁))
          (correct x₁)))
      (PathStructure.trans~ PC
        (cong-decode decode (PathStructure.sym~ PB p₂))
        (correct x₂)))

-- Receipt transport in the homotopy fibre: pinned point fixed,
-- path component composed.  Drift remains movement inside fibre.
h-transport :
  ∀ {A B : Set} (P : PathStructure B) {f : A → B} {y y' : B} →
  PathStructure.Rel P y y' → HFibre P f y → HFibre P f y'
h-transport P p (x , q) = x , PathStructure.trans~ P q p

h-transport-preserves-point :
  ∀ {A B : Set} (P : PathStructure B) {f : A → B} {y y' : B}
    (p : PathStructure.Rel P y y') (e : HFibre P f y) →
  fst (h-transport P p e) ≡ fst e
h-transport-preserves-point P p (x , q) = refl

-- Instance: ≡ is a path structure, and HFibre at ≡ is Echo.
-- Slice 1 is the set-level shadow of rung 7.
eq-path-structure : ∀ {B : Set} → PathStructure B
eq-path-structure = record
  { Rel = _≡_ ; refl~ = refl ; sym~ = sym ; trans~ = trans
  }

hfibre-eq-is-echo :
  ∀ {A B : Set} (f : A → B) (y : B) →
  HFibre (eq-path-structure {B}) f y ≡₁ Echo f y
hfibre-eq-is-echo f y = refl₁
