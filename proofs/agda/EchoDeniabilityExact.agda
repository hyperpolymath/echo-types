{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}

-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- Three small facts about the toy two-point model of `EchoDeniability`.
--
-- `EchoDeniability.partial-deniable-restricted` only restates its
-- hypothesis.  This module adds:
--
--   * `separated`             : two residues that no opener tells apart
--                               are equal;
--   * `deniable⇔collapses`    : a producer is deniable exactly when it
--                               sends both histories to one residue;
--   * `constant⇔universal`    : an opener is constant exactly when every
--                               producer is deniable against it;
--
-- Not shown here: `IsConstantOpener d` unfolds by definition to
-- `d (produce-partial Intact) ≡ d (produce-partial Lost)`, so "the
-- constant openers are exactly those the partial producer is deniable
-- against" is an unfolding, not a theorem, and is not stated.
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
-- against it.  The right-to-left half is instantiation at
-- `produce-partial`, since `IsConstantOpener` is defined through it.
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

