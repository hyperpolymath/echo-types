{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

-- EchoLoss: the Loss grade, ℕ ∪ {∞} as the min-plus (tropical) semiring.
--
--   _⊕_ = min, identity inf     (choice between alternatives)
--   _⊗_ = +,   identity fin 0,  inf absorbing (sequential accumulation)
--
-- plus the numeric loss order _≤L_ (r ≤L s: s loses at least as much as r)
-- and its agreement with the tropical natural order (r ≤L s iff r ⊕ s ≡ r).
--
-- This is the main-tree counterpart of the experimental
-- `experimental.echo-additive.Grade` (R0). It is a fresh, self-contained
-- module: it does NOT import the experimental tree (firewall), and it uses
-- the name `Loss` so it cannot be confused with `EchoGraded.Grade` (the
-- three-element thin poset of R-2026-05-18).
--
-- What this module IS: a grade algebra and its laws.
-- What this module IS NOT: a modality. The graded modality D and its
-- variance live in EchoLossVariance.

module EchoLoss where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; trans)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (map′)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)

----------------------------------------------------------------------
-- The carrier.

data Loss : Set where
  fin : ℕ → Loss     -- n units of loss; fin 0 is no loss
  inf : Loss         -- total loss (erasure)

-- Projection-based (no indexed match: keeps -W error clean under
-- --cubical-compatible).
fin-pred : Loss → ℕ
fin-pred (fin n) = n
fin-pred inf     = zero

fin-injective : ∀ {m n} → fin m ≡ fin n → m ≡ n
fin-injective = cong fin-pred

-- inf and fin n are distinct (via a discriminating function).
inf≢fin : ∀ {n} → inf ≡ fin n → ⊥
inf≢fin e = subst-⊤ (cong is-inf e) tt
  where
    is-inf : Loss → Set
    is-inf (fin _) = ⊥
    is-inf inf     = ⊤
    subst-⊤ : ∀ {X Y : Set} → X ≡ Y → X → Y
    subst-⊤ refl x = x

_≟L_ : (r s : Loss) → Dec (r ≡ s)
fin m ≟L fin n = map′ (cong fin) fin-injective (m N.≟ n)
fin m ≟L inf   = no (λ e → inf≢fin (sym e))
inf   ≟L fin n = no inf≢fin
inf   ≟L inf   = yes refl

-- Loss is a set (equality proofs are unique). Derived from decidable
-- equality (Hedberg); this is NOT a global UIP or K assumption.
Loss-isSet : ∀ {r s : Loss} (p q : r ≡ s) → p ≡ q
Loss-isSet = Decidable⇒UIP.≡-irrelevant _≟L_

----------------------------------------------------------------------
-- Operations.

0L : Loss
0L = fin 0

infixl 7 _⊗_
_⊗_ : Loss → Loss → Loss
fin m ⊗ fin n = fin (m + n)
fin _ ⊗ inf   = inf
inf   ⊗ _     = inf

infixl 6 _⊕_
_⊕_ : Loss → Loss → Loss
fin m ⊕ fin n = fin (m ⊓ n)
fin m ⊕ inf   = fin m
inf   ⊕ s     = s

----------------------------------------------------------------------
-- (Loss, ⊗, 0L) is a commutative monoid with absorbing inf.

⊗-identityˡ : ∀ r → 0L ⊗ r ≡ r
⊗-identityˡ (fin n) = refl
⊗-identityˡ inf     = refl

⊗-identityʳ : ∀ r → r ⊗ 0L ≡ r
⊗-identityʳ (fin n) = cong fin (N.+-identityʳ n)
⊗-identityʳ inf     = refl

⊗-assoc : ∀ r s t → (r ⊗ s) ⊗ t ≡ r ⊗ (s ⊗ t)
⊗-assoc (fin m) (fin n) (fin k) = cong fin (N.+-assoc m n k)
⊗-assoc (fin m) (fin n) inf     = refl
⊗-assoc (fin m) inf     t       = refl
⊗-assoc inf     s       t       = refl

⊗-comm : ∀ r s → r ⊗ s ≡ s ⊗ r
⊗-comm (fin m) (fin n) = cong fin (N.+-comm m n)
⊗-comm (fin m) inf     = refl
⊗-comm inf     (fin n) = refl
⊗-comm inf     inf     = refl

⊗-zeroˡ : ∀ r → inf ⊗ r ≡ inf
⊗-zeroˡ r = refl

⊗-zeroʳ : ∀ r → r ⊗ inf ≡ inf
⊗-zeroʳ (fin n) = refl
⊗-zeroʳ inf     = refl

----------------------------------------------------------------------
-- (Loss, ⊕, inf) is an idempotent commutative monoid.

⊕-identityˡ : ∀ r → inf ⊕ r ≡ r
⊕-identityˡ r = refl

⊕-identityʳ : ∀ r → r ⊕ inf ≡ r
⊕-identityʳ (fin n) = refl
⊕-identityʳ inf     = refl

⊕-assoc : ∀ r s t → (r ⊕ s) ⊕ t ≡ r ⊕ (s ⊕ t)
⊕-assoc (fin m) (fin n) (fin k) = cong fin (N.⊓-assoc m n k)
⊕-assoc (fin m) (fin n) inf     = refl
⊕-assoc (fin m) inf     (fin k) = refl
⊕-assoc (fin m) inf     inf     = refl
⊕-assoc inf     s       t       = refl

⊕-comm : ∀ r s → r ⊕ s ≡ s ⊕ r
⊕-comm (fin m) (fin n) = cong fin (N.⊓-comm m n)
⊕-comm (fin m) inf     = refl
⊕-comm inf     (fin n) = refl
⊕-comm inf     inf     = refl

⊕-idem : ∀ r → r ⊕ r ≡ r
⊕-idem (fin n) = cong fin (N.⊓-idem n)
⊕-idem inf     = refl

----------------------------------------------------------------------
-- Distributivity: (Loss, ⊕, ⊗, inf, 0L) is the min-plus semiring.

⊗-distribˡ-⊕ : ∀ r s t → r ⊗ (s ⊕ t) ≡ (r ⊗ s) ⊕ (r ⊗ t)
⊗-distribˡ-⊕ (fin m) (fin n) (fin k) = cong fin (N.+-distribˡ-⊓ m n k)
⊗-distribˡ-⊕ (fin m) (fin n) inf     = refl
⊗-distribˡ-⊕ (fin m) inf     (fin k) = refl
⊗-distribˡ-⊕ (fin m) inf     inf     = refl
⊗-distribˡ-⊕ inf     s       t       = refl

⊗-distribʳ-⊕ : ∀ r s t → (s ⊕ t) ⊗ r ≡ (s ⊗ r) ⊕ (t ⊗ r)
⊗-distribʳ-⊕ r s t =
  trans (⊗-comm (s ⊕ t) r)
    (trans (⊗-distribˡ-⊕ r s t)
      (cong₂′ (⊗-comm r s) (⊗-comm r t)))
  where
    cong₂′ : ∀ {a b c d} → a ≡ b → c ≡ d → a ⊕ c ≡ b ⊕ d
    cong₂′ refl refl = refl

----------------------------------------------------------------------
-- The loss order. r ≤L s : s is at least as lossy as r.
--
-- Defined by recursion on the grades (a computing relation), not as an
-- indexed data family: matching on an indexed family at index `fin m`
-- needs constructor injectivity, which --cubical-compatible flags
-- (UnsupportedIndexedMatch) and -W error rejects.

infix 4 _≤L_
_≤L_ : Loss → Loss → Set
fin m ≤L fin n = m ≤ n
fin m ≤L inf   = ⊤
inf   ≤L fin n = ⊥
inf   ≤L inf   = ⊤

≤L-refl : ∀ r → r ≤L r
≤L-refl (fin n) = N.≤-refl
≤L-refl inf     = tt

≤L-inf : ∀ r → r ≤L inf
≤L-inf (fin n) = tt
≤L-inf inf     = tt

≤L-trans : ∀ r s t → r ≤L s → s ≤L t → r ≤L t
≤L-trans (fin m) (fin n) (fin k) p q = N.≤-trans p q
≤L-trans (fin m) (fin n) inf     p q = tt
≤L-trans (fin m) inf     inf     p q = tt
≤L-trans (fin m) inf     (fin k) p q = ⊥-elim q
≤L-trans inf     (fin n) t       p q = ⊥-elim p
≤L-trans inf     inf     (fin k) p q = ⊥-elim q
≤L-trans inf     inf     inf     p q = tt

-- The order is propositional (thin).
≤L-prop : ∀ r s (p q : r ≤L s) → p ≡ q
≤L-prop (fin m) (fin n) p q = N.≤-irrelevant p q
≤L-prop (fin m) inf     p q = refl
≤L-prop inf     (fin n) p q = ⊥-elim p
≤L-prop inf     inf     p q = refl

-- 0L is the least element (no loss is below everything).
0L≤ : ∀ r → 0L ≤L r
0L≤ (fin n) = z≤n
0L≤ inf     = tt

-- inf is not below any finite loss.
inf≰fin : ∀ n → ¬ (inf ≤L fin n)
inf≰fin n p = p

-- ⊗ is monotone in both arguments.
⊗-mono : ∀ r r′ s s′ → r ≤L r′ → s ≤L s′ → r ⊗ s ≤L r′ ⊗ s′
⊗-mono (fin m) (fin m′) (fin n) (fin n′) p q = N.+-mono-≤ p q
⊗-mono (fin m) (fin m′) (fin n) inf      p q = tt
⊗-mono (fin m) (fin m′) inf     (fin n′) p q = ⊥-elim q
⊗-mono (fin m) (fin m′) inf     inf      p q = tt
⊗-mono (fin m) inf      s       s′       p q = ≤L-inf (fin m ⊗ s)
⊗-mono inf     (fin m′) s       s′       p q = ⊥-elim p
⊗-mono inf     inf      s       s′       p q = tt

-- Agreement with the tropical natural order: r ≤L s iff r ⊕ s ≡ r.
≤L⇒⊕ : ∀ r s → r ≤L s → r ⊕ s ≡ r
≤L⇒⊕ (fin m) (fin n) p = cong fin (N.m≤n⇒m⊓n≡m p)
≤L⇒⊕ (fin m) inf     p = refl
≤L⇒⊕ inf     (fin n) p = ⊥-elim p
≤L⇒⊕ inf     inf     p = refl

⊕⇒≤L : ∀ r s → r ⊕ s ≡ r → r ≤L s
⊕⇒≤L (fin m) (fin n) e = N.m⊓n≡m⇒m≤n (fin-injective e)
⊕⇒≤L (fin m) inf     e = tt
⊕⇒≤L inf     (fin n) e = ⊥-elim (inf≢fin (sym e))
⊕⇒≤L inf     inf     e = tt

-- Finite losses compose to a finite loss.
⊗-fin : ∀ m n → fin m ⊗ fin n ≡ fin (m + n)
⊗-fin m n = refl
