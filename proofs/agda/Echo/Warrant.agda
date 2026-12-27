{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module Echo.Warrant where

open import Echo using (Echo)
open import Echo.Recovery using (view; QueryRecovery)
import Echo.Unsectioned as U
import Echo.UnsectionedSlice2 as S
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Translate fibre witnesses by path induction. Both composites recover the
-- whole pair, including its equality proof. No assumption on B is used.
to-family : ∀ {A B : Set} (f : A → B) {y} → Echo f y → U.Echo f y
to-family f (x , refl) = x U., U.refl

from-family : ∀ {A B : Set} (f : A → B) {y} → U.Echo f y → Echo f y
from-family f (x U., U.refl) = x , refl

from-to-family : ∀ {A B : Set} (f : A → B) {y} (e : Echo f y) →
  from-family f (to-family f e) ≡ e
from-to-family f (x , refl) = refl

to-from-family : ∀ {A B : Set} (f : A → B) {y} (e : U.Echo f y) →
  to-family f (from-family f e) U.≡ e
to-from-family f (x U., U.refl) = U.refl

private
  local-path : ∀ {A : Set} {x y : A} → x ≡ y → x U.≡ y
  local-path refl = U.refl

-- A decoder gives a warrant only with evidence the joint view was reached.
recovery→warrant :
  ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} {v} →
  QueryRecovery f r q → Echo (view f r) v → U.Warrant (view f r) q v
recovery→warrant {f = f} {r = r} {q = q} d e =
  U.warrant-from-decode {f = view f r} q
    (λ z → QueryRecovery.answer d (proj₁ z) (proj₂ z))
    (λ x p → U.trans
      (U.cong (λ z → QueryRecovery.answer d (proj₁ z) (proj₂ z)) (U.sym p))
      (local-path (QueryRecovery.correct d x)))
    (to-family (view f r) e)

-- Agreement on sources suffices for equality of fibre points when the
-- codomain is a set. This is the only use of proof uniqueness here.
private
  same-point : ∀ {A B : Set} (f : A → B) {y} → S.isSet B →
    (e e′ : U.Echo f y) → U.fst e U.≡ U.fst e′ → e U.≡ e′
  same-point f {y} setB (x U., p) (.x U., p′) U.refl =
    U.cong (λ t → x U., t) (setB (f x) y p p′)

identity-warrant→contr : ∀ {A B : Set} (f : A → B) {y} → S.isSet B →
  U.Warrant f (λ x → x) y → S.isContr (U.Echo f y)
identity-warrant→contr f setB w@(x U., (p U., _)) =
  (x U., p) U., (λ e → same-point f setB (x U., p) e
    (S.warrant-id-agree f w (x U., p) e))

-- The particular total-space map has contractible fibres directly.
-- Induction on the outer path leaves its canonical centre definitionally.
-- This avoids any general theorem about upgrading arbitrary quasi-inverses.
total-isEquiv : ∀ {A B : Set} (f : A → B) → S.isEquiv (U.toTotal f)
total-isEquiv {B = B} f t = centre t U., contract t
  where
  centre : (u : U.Σ B (U.Echo f)) → U.Echo (U.toTotal f) u
  centre u = U.fromTotal f u U., U.total-roundtrip₂ f u

  contract : (u : U.Σ B (U.Echo f)) (e : U.Echo (U.toTotal f) u) →
             centre u U.≡ e
  contract .(U.toTotal f x) (x U., U.refl) = U.refl
