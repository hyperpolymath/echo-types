{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}

-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- Exactness and minimality of the constant-opener class for the toy
-- two-point model of `EchoDeniability`.
--
-- `EchoDeniability.partial-deniable-restricted` only restates its
-- hypothesis.  This module proves what that row left unproved:
--
--   * `separated`             : two residues that no opener tells apart
--                               are equal;
--   * `deniable⇔collapses`    : a producer is deniable exactly when it
--                               sends both histories to one residue;
--   * `constant⇔universal`    : an opener is constant exactly when every
--                               producer is deniable against it;
--   * `constant-class-largest`: any class of openers against which the
--                               partial producer is deniable lies inside
--                               the constant openers (so that class is
--                               the largest such class);
--   * `constant-class-exact`  : against the partial producer the
--                               condition is the constant-opener
--                               condition, in both directions.
--
-- Scope: the two-point `History` and `Residue` of `EchoDeniability`
-- only.  No cryptographic, side-channel or adaptive-adversary claim.

module EchoDeniabilityExact where

open import EchoDeniability

open import Data.Empty        using (⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong)

-- Openers separate residues.
separated : (r s : Residue) →
            ((d : Residue → History) → d r ≡ d s) → r ≡ s
separated Trace  Trace  _ = refl
separated Erased Erased _ = refl
separated Trace  Erased h = ⊥-elim (Intact≢Lost (h partial-witness))
separated Erased Trace  h = ⊥-elim (Intact≢Lost (sym (h partial-witness)))

-- A producer is deniable exactly when it collapses the two histories.
deniable→collapses : (f : History → Residue) →
                     IsDeniable f → f Intact ≡ f Lost
deniable→collapses f den = separated (f Intact) (f Lost) den

collapses→deniable : (f : History → Residue) →
                     f Intact ≡ f Lost → IsDeniable f
collapses→deniable f eq d = cong d eq

deniable⇔collapses : (f : History → Residue) →
  (IsDeniable f → f Intact ≡ f Lost) × (f Intact ≡ f Lost → IsDeniable f)
deniable⇔collapses f = deniable→collapses f , collapses→deniable f

-- An opener is constant exactly when every producer is deniable
-- against it.
constant→universal : (d : Residue → History) → IsConstantOpener d →
                     (f : History → Residue) → d (f Intact) ≡ d (f Lost)
constant→universal d c f = lemma (f Intact) (f Lost)
  where
  lemma : (r s : Residue) → d r ≡ d s
  lemma Trace  Trace  = refl
  lemma Erased Erased = refl
  lemma Trace  Erased = c
  lemma Erased Trace  = sym c

universal→constant : (d : Residue → History) →
                     ((f : History → Residue) → d (f Intact) ≡ d (f Lost)) →
                     IsConstantOpener d
universal→constant d u = u produce-partial

constant⇔universal : (d : Residue → History) →
  (IsConstantOpener d → (f : History → Residue) → d (f Intact) ≡ d (f Lost))
  × (((f : History → Residue) → d (f Intact) ≡ d (f Lost)) → IsConstantOpener d)
constant⇔universal d = constant→universal d , universal→constant d

-- Exactness against the partial producer, both directions.
constant-class-exact : (d : Residue → History) →
  (IsConstantOpener d → d (produce-partial Intact) ≡ d (produce-partial Lost))
  × (d (produce-partial Intact) ≡ d (produce-partial Lost) → IsConstantOpener d)
constant-class-exact d = (λ c → c) , (λ e → e)

-- Largest class: any class of openers against which the partial
-- producer is deniable is contained in the constant openers.
constant-class-largest :
  (P : (Residue → History) → Set) →
  ((d : Residue → History) → P d →
     d (produce-partial Intact) ≡ d (produce-partial Lost)) →
  (d : Residue → History) → P d → IsConstantOpener d
constant-class-largest P h d p = h d p

-- The class is proper: `partial-witness` is not a constant opener.
partial-witness-not-constant : IsConstantOpener partial-witness → Intact ≡ Lost
partial-witness-not-constant c = c
