{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module Echo.Recovery where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (injective⇒≤)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import EchoEpistemicResidue using (module Retention)
open import EchoFiniteResidue using (ExactRecovery)

-- The observer obtains both coordinates. All decoders here are total,
-- with a correctness obligation only on views reached from A.
view : ∀ {A B R : Set} → (A → B) → (A → R) → A → B × R
view f r x = f x , r x

record QueryRecovery {A B R Q : Set}
  (f : A → B) (r : A → R) (q : A → Q) : Set where
  field
    answer : B → R → Q
    correct : ∀ x → answer (f x) (r x) ≡ q x

as-factor : ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} →
  QueryRecovery f r q → Retention.Factors (view f r) q
as-factor d = (λ v → QueryRecovery.answer d (proj₁ v) (proj₂ v)) , QueryRecovery.correct d

from-factor : ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} →
  Retention.Factors (view f r) q → QueryRecovery f r q
from-factor (h , p) = record { answer = λ b t → h (b , t) ; correct = p }

exact→query : ∀ {A B R Q : Set} {f : A → B} {r : A → R} →
  ExactRecovery f r → (query : A → Q) →
              QueryRecovery f r query
exact→query d query = record
  { answer = λ b t → query (ExactRecovery.recover d b t)
  ; correct = λ x → cong query (ExactRecovery.roundtrip d x)
  }

identity→exact : ∀ {A B R : Set} {f : A → B} {r : A → R} →
  QueryRecovery f r (λ x → x) → ExactRecovery f r
identity→exact d = record
  { recover = QueryRecovery.answer d
  ; roundtrip = QueryRecovery.correct d
  }

query-separates : ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} →
  QueryRecovery f r q →
  ∀ {x z} → f x ≡ f z → r x ≡ r z → q x ≡ q z
query-separates d {x} {z} output residue =
  trans (sym (QueryRecovery.correct d x))
    (trans (cong₂ (QueryRecovery.answer d) output residue)
           (QueryRecovery.correct d z))

-- Least in the factor preorder on *joint* observations with f fixed.
-- The factoring map preserves the first coordinate even off the image.
keep-query : ∀ {A B Q : Set} (f : A → B) (q : A → Q) → QueryRecovery f q q
keep-query f q = record { answer = λ _ t → t ; correct = λ _ → refl }

least-view : ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} →
  QueryRecovery f r q → Retention.Factors (view f r) (view f q)
least-view {f = f} d =
  (λ v → proj₁ v , QueryRecovery.answer d (proj₁ v) (proj₂ v)) ,
  (λ x → cong (λ z → f x , z) (QueryRecovery.correct d x))

from-view : ∀ {A B R Q : Set} {f : A → B} {r : A → R} {q : A → Q} →
  Retention.Factors (view f r) (view f q) → QueryRecovery f r q
from-view (h , p) = record
  { answer = λ b t → proj₂ (h (b , t))
  ; correct = λ x → cong proj₂ (p x)
  }

-- Equal policy views must give equal observations. This covers precisely
-- the values named in the model, with no operational side-channel claim.
Safe : ∀ {A L B : Set} → (A → L) → (A → B) → Set
Safe low obs = ∀ x z → low x ≡ low z → obs x ≡ obs z

safe-required : ∀ {A B R Q L : Set} {f : A → B} {r : A → R} {q : A → Q} {low : A → L} →
  QueryRecovery f r q → Safe low (view f r) →
                Safe low f × Safe low q
safe-required d same =
  (λ x z p → cong proj₁ (same x z p)) ,
  (λ x z p → query-separates d {x} {z}
    (cong proj₁ (same x z p)) (cong proj₂ (same x z p)))

safe-canonical : ∀ {A B Q L : Set} {f : A → B} {q : A → Q} {low : A → L} →
  Safe low f → Safe low q → Safe low (view f q)
safe-canonical output query x z p =
  cong₂ _,_ (output x z p) (query x z p)

-- Existence permits *any* small residue alphabet. The sufficient direction
-- constructs one, so no choice of representatives or quotient is needed.
SafeSolution : ∀ {A L B Q : Set} → (A → L) → (A → B) → (A → Q) → Set₁
SafeSolution {A = A} low f q =
  Σ Set λ R → Σ (A → R) λ r → QueryRecovery f r q × Safe low (view f r)

solution→safe : ∀ {A B Q L : Set} {f : A → B} {q : A → Q} {low : A → L} →
  SafeSolution low f q → Safe low f × Safe low q
solution→safe {low = low} (_ , _ , d , same) = safe-required {low = low} d same

safe→solution : ∀ {A B Q L : Set} {f : A → B} {q : A → Q} {low : A → L} →
  Safe low f → Safe low q → SafeSolution low f q
safe→solution {Q = Q} {f = f} {q = q} {low = low} output query =
  Q , q , keep-query f q , safe-canonical {low = low} {f = f} {q = q} output query

-- Select sources with distinct query values in a single output fibre.
-- The decoder forces an injection into the available residue alphabet.
finite-query-bound :
  ∀ {A B Q : Set} {f : A → B} {q : A → Q} {n k : ℕ} {r : A → Fin k} →
  QueryRecovery f r q → (select : Fin n → A) →
  (∀ {i j} → q (select i) ≡ q (select j) → i ≡ j) →
  (y : B) → (∀ i → f (select i) ≡ y) → n ≤ k
finite-query-bound {r = r} d select apart y fibre =
  injective⇒≤ {f = λ i → r (select i)}
    (λ {i} {j} p → apart {i} {j}
      (query-separates d {select i} {select j}
        (trans (fibre i) (sym (fibre j))) p))
