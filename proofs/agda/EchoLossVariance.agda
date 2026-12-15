{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

-- EchoLossVariance: the variance of the echo grade over Loss.
--
-- Grade: Loss = ℕ ∪ {∞}, min-plus (EchoLoss). ⊗ = + is the grading
-- monoid (unit fin 0); ⊕ = min gives the loss order _≤L_.
--
-- V1  The modality.  D : Loss → Set → Set, the RETAINED-RESIDUE carrier:
--       D (fin n) A = A     (what survived n units of loss)
--       D inf     A = ⊤     (total loss: nothing survives)
--     with its action on maps and the functor laws (pointwise ≡).
--     The finite grade is static bookkeeping; only inf changes the carrier.
--
-- V2  The chosen home: a graded MONAD over (Loss, ⊗, fin 0), with
--     subeffecting along the loss order (degrade : r ≤L s → D r ⇒ D s).
--     η : A → D 0L A, μ : D r (D s A) → D (r ⊗ s) A; both unit laws and
--     associativity, with grades transported along the ⊗ laws; η, μ and
--     degrade natural; degrade functorial and compatible with μ.
--
-- V3  What is refuted, machine-checked, for ANY carrier E with total
--     erasure (E inf ⊥ inhabited — in particular for D):
--       (a) a counit at fin 0 together with RECOVERY-direction
--           approximation  r ≤L s → E s ⇒ E r  (any graded comonad whose
--           approximation lowers loss);
--       (b) an all-grade counit  E r A → A  (so no adjunction F_r ⊣ U_r with
--           U_r = Id at every grade: its counit at inf is this map);
--       (c) for D, any left inverse of erasure into inf.
--
--     What is NOT refuted, and cannot be — proved here as a BOUNDARY:
--       D also carries a bare (unordered) graded comonad over
--       (Loss, ⊗, fin 0), and that comonad is compatible with the
--       FORGET-direction degrade. So "no graded comonad over Loss" is FALSE
--       for this carrier, as it already is for EchoErasingGradedComonad.
--       The discriminator is the DIRECTION of grade approximation
--       (lower loss = recovery: refuted; raise loss = forgetting: fine),
--       not the monoid (Loss, ⊗, 0).
--
--     Why the monad is nonetheless the home: μ is the operation that
--     ACCUMULATES loss (nested lossy steps compose by ⊗), η is the
--     lossless embedding, and subeffecting is forgetting. These are the
--     operations a consumer sequencing lossy steps uses. The comonad δ
--     exists for this carrier only because finite grades retain content;
--     it adds no recovery.
--
-- V4  Recoverability.  Recovery recover n : D (fin n) A → A exists exactly on
--     finite grades; it is compatible with μ (recover (m+n) ∘ μ =
--     recover m ∘ mapD (recover n)), with η, and with degrade; composed
--     with the exact fibre section/retraction (EchoTotalCompletion) it is
--     the identity at every finite grade. At inf recovery is refuted (V3).
--
-- Not mechanised here (stated, not claimed): that the graded Kleisli /
-- Eilenberg–Moore construction gives a graded adjunction inducing this
-- monad (Fujii–Katsumata–Melliès). V2 does not depend on it.
--
-- Honours R-2026-05-18 (retracted: the thin-poset GEcho reindexing as a
-- graded comonad). Nothing here re-reads GEcho; D is a different object,
-- and its comonad is stated as a boundary, not as the home.

module EchoLossVariance where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; proj₁)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import EchoTotalCompletion using (encode; decode; decode-encode)
open import EchoLoss

----------------------------------------------------------------------
-- V1 — the modality D and its functor laws.

D : Loss → Set → Set
D (fin n) A = A
D inf     A = ⊤

mapD : ∀ r {A B : Set} → (A → B) → D r A → D r B
mapD (fin n) f x = f x
mapD inf     f x = tt

mapD-id : ∀ r {A : Set} (x : D r A) → mapD r (λ a → a) x ≡ x
mapD-id (fin n) x = refl
mapD-id inf     x = refl

mapD-∘ : ∀ r {A B C : Set} (g : B → C) (f : A → B) (x : D r A) →
  mapD r (λ a → g (f a)) x ≡ mapD r g (mapD r f x)
mapD-∘ (fin n) g f x = refl
mapD-∘ inf     g f x = refl

mapD-cong : ∀ r {A B : Set} {f g : A → B} →
  (∀ a → f a ≡ g a) → (x : D r A) → mapD r f x ≡ mapD r g x
mapD-cong (fin n) e x = e x
mapD-cong inf     e x = refl

----------------------------------------------------------------------
-- Grade transport. The laws are stated with the standard `subst`; they
-- are proved through `coeD`, which recurses on the grades instead of
-- matching on the path (so no constructor injectivity is needed).

coeD : ∀ r s {A : Set} → r ≡ s → D r A → D s A
coeD (fin m) (fin n) e x = x
coeD (fin m) inf     e x = ⊥-elim (inf≢fin (sym e))
coeD inf     (fin n) e x = ⊥-elim (inf≢fin e)
coeD inf     inf     e x = x

coeD-refl : ∀ r {A : Set} (x : D r A) → coeD r r refl x ≡ x
coeD-refl (fin n) x = refl
coeD-refl inf     x = refl

subst≡coeD : ∀ r s {A : Set} (e : r ≡ s) (x : D r A) →
  subst (λ k → D k A) e x ≡ coeD r s e x
subst≡coeD r .r refl x = sym (coeD-refl r x)

----------------------------------------------------------------------
-- V2 — the graded monad.

η : ∀ {A : Set} → A → D 0L A
η a = a

μ : ∀ r s {A : Set} → D r (D s A) → D (r ⊗ s) A
μ (fin m) (fin n) x = x
μ (fin m) inf     x = tt
μ inf     s       x = tt

-- Left unit:  μ 0 r ∘ η ≡ id   (transported along ⊗-identityˡ).
μ-unitˡ : ∀ r {A : Set} (x : D r A) →
  subst (λ k → D k A) (⊗-identityˡ r) (μ 0L r (η x)) ≡ x
μ-unitˡ (fin n) x = refl
μ-unitˡ inf     x = refl

-- Right unit:  μ r 0 ∘ mapD r η ≡ id   (transported along ⊗-identityʳ).
μ-unitʳ : ∀ r {A : Set} (x : D r A) →
  subst (λ k → D k A) (⊗-identityʳ r) (μ r 0L (mapD r η x)) ≡ x
μ-unitʳ (fin n) x = subst≡coeD (fin (n + 0)) (fin n) (⊗-identityʳ (fin n)) x
μ-unitʳ inf     x = refl

-- Associativity (transported along ⊗-assoc).
μ-assoc : ∀ r s t {A : Set} (x : D r (D s (D t A))) →
  subst (λ k → D k A) (⊗-assoc r s t) (μ (r ⊗ s) t (μ r s x))
    ≡ μ r (s ⊗ t) (mapD r (μ s t) x)
μ-assoc (fin m) (fin n) (fin k) x =
  subst≡coeD (fin ((m + n) + k)) (fin (m + (n + k))) (⊗-assoc (fin m) (fin n) (fin k)) x
μ-assoc (fin m) (fin n) inf     x = refl
μ-assoc (fin m) inf     t       x = refl
μ-assoc inf     s       t       x = refl

-- Naturality of η and μ.
η-natural : ∀ {A B : Set} (f : A → B) (a : A) → mapD 0L f (η a) ≡ η (f a)
η-natural f a = refl

μ-natural : ∀ r s {A B : Set} (f : A → B) (x : D r (D s A)) →
  μ r s (mapD r (mapD s f) x) ≡ mapD (r ⊗ s) f (μ r s x)
μ-natural (fin m) (fin n) f x = refl
μ-natural (fin m) inf     f x = refl
μ-natural inf     s       f x = refl

-- Subeffecting: degradation along the loss order (forget more).
degrade : ∀ r s {A : Set} → r ≤L s → D r A → D s A
degrade (fin m) (fin n) p x = x
degrade (fin m) inf     p x = tt
degrade inf     (fin n) p x = ⊥-elim p
degrade inf     inf     p x = tt

degrade-refl : ∀ r {A : Set} (x : D r A) → degrade r r (≤L-refl r) x ≡ x
degrade-refl (fin n) x = refl
degrade-refl inf     x = refl

degrade-trans : ∀ r s t {A : Set} (p : r ≤L s) (q : s ≤L t) (x : D r A) →
  degrade s t q (degrade r s p x) ≡ degrade r t (≤L-trans r s t p q) x
degrade-trans (fin m) (fin n) (fin k) p q x = refl
degrade-trans (fin m) (fin n) inf     p q x = refl
degrade-trans (fin m) inf     (fin k) p q x = ⊥-elim q
degrade-trans (fin m) inf     inf     p q x = refl
degrade-trans inf     (fin n) t       p q x = ⊥-elim p
degrade-trans inf     inf     (fin k) p q x = ⊥-elim q
degrade-trans inf     inf     inf     p q x = refl

degrade-natural : ∀ r s {A B : Set} (p : r ≤L s) (f : A → B) (x : D r A) →
  degrade r s p (mapD r f x) ≡ mapD s f (degrade r s p x)
degrade-natural (fin m) (fin n) p f x = refl
degrade-natural (fin m) inf     p f x = refl
degrade-natural inf     (fin n) p f x = ⊥-elim p
degrade-natural inf     inf     p f x = refl

-- μ respects degradation: degrading the outer and inner grades then
-- multiplying equals multiplying then degrading along ⊗-mono.
μ-degrade : ∀ r r′ s s′ {A : Set} (p : r ≤L r′) (q : s ≤L s′)
  (x : D r (D s A)) →
  μ r′ s′ (degrade r r′ p (mapD r (degrade s s′ q) x))
    ≡ degrade (r ⊗ s) (r′ ⊗ s′) (⊗-mono r r′ s s′ p q) (μ r s x)
μ-degrade (fin m) (fin m′) (fin n) (fin n′) p q x = refl
μ-degrade (fin m) (fin m′) (fin n) inf      p q x = refl
μ-degrade (fin m) (fin m′) inf     (fin n′) p q x = ⊥-elim q
μ-degrade (fin m) (fin m′) inf     inf      p q x = refl
μ-degrade (fin m) inf      s       s′       p q x = refl
μ-degrade inf     (fin m′) s       s′       p q x = ⊥-elim p
μ-degrade inf     inf      s       s′       p q x = refl

-- The packaged home (V2).
record LossGradedMonad : Set₁ where
  field
    M      : Loss → Set → Set
    mapM   : ∀ r {A B : Set} → (A → B) → M r A → M r B
    unit   : ∀ {A : Set} → A → M 0L A
    join   : ∀ r s {A : Set} → M r (M s A) → M (r ⊗ s) A
    join-unitˡ : ∀ r {A : Set} (x : M r A) →
      subst (λ k → M k A) (⊗-identityˡ r) (join 0L r (unit x)) ≡ x
    join-unitʳ : ∀ r {A : Set} (x : M r A) →
      subst (λ k → M k A) (⊗-identityʳ r) (join r 0L (mapM r unit x)) ≡ x
    join-assoc : ∀ r s t {A : Set} (x : M r (M s (M t A))) →
      subst (λ k → M k A) (⊗-assoc r s t) (join (r ⊗ s) t (join r s x))
        ≡ join r (s ⊗ t) (mapM r (join s t) x)
    weaken : ∀ r s {A : Set} → r ≤L s → M r A → M s A

loss-graded-monad : LossGradedMonad
loss-graded-monad = record
  { M = D ; mapM = mapD ; unit = η ; join = μ
  ; join-unitˡ = μ-unitˡ ; join-unitʳ = μ-unitʳ ; join-assoc = μ-assoc
  ; weaken = degrade
  }

----------------------------------------------------------------------
-- V3 — refutations (for any carrier with total erasure).

-- Total erasure: the fully lossy grade is inhabited even over the empty
-- type ("an echo of nothing survives total loss"). D satisfies it.
TotalErasure : (Loss → Set → Set) → Set
TotalErasure E = E inf ⊥

D-total-erasure : TotalErasure D
D-total-erasure = tt

-- (a) Counit at the unit grade + recovery-direction approximation.
-- No laws are assumed: refuting the bare data refutes every structure
-- (graded comonad or otherwise) that contains it.
record RecoveryOrdered (E : Loss → Set → Set) : Set₁ where
  field
    counit  : ∀ {A : Set} → E 0L A → A
    recover : ∀ r s {A : Set} → r ≤L s → E s A → E r A

no-recovery-ordered : ∀ E → TotalErasure E → ¬ RecoveryOrdered E
no-recovery-ordered E erased R =
  counit (recover 0L inf tt erased)
  where open RecoveryOrdered R

-- (b) An all-grade counit (the counit of an adjunction F_r ⊣ U_r with
-- U_r = Id at every grade, F_r = E r).
no-all-grade-counit : ∀ E → TotalErasure E → ¬ (∀ r {A : Set} → E r A → A)
no-all-grade-counit E erased ε = ε inf erased

-- (c) For D: erasure into inf has no left inverse.
erase : ∀ {A : Set} → A → D inf A
erase a = tt

no-erase-retraction : ¬ (∀ {A : Set} → Σ (D inf A → A) λ r → ∀ a → r (erase a) ≡ a)
no-erase-retraction h = proj₁ (h {⊥}) tt

-- Corollaries for D.
D-no-recovery-ordered : ¬ RecoveryOrdered D
D-no-recovery-ordered = no-recovery-ordered D D-total-erasure

D-no-all-grade-counit : ¬ (∀ r {A : Set} → D r A → A)
D-no-all-grade-counit = no-all-grade-counit D D-total-erasure

----------------------------------------------------------------------
-- V3 BOUNDARY — what is NOT refuted: D's bare graded comonad.

ε : ∀ {A : Set} → D 0L A → A
ε x = x

δ : ∀ r s {A : Set} → D (r ⊗ s) A → D r (D s A)
δ (fin m) (fin n) x = x
δ (fin m) inf     x = tt
δ inf     s       x = tt

δ-counitˡ : ∀ r {A : Set} (x : D (0L ⊗ r) A) →
  ε (δ 0L r x) ≡ subst (λ k → D k A) (⊗-identityˡ r) x
δ-counitˡ (fin n) x = refl
δ-counitˡ inf     x = refl

δ-counitʳ : ∀ r {A : Set} (x : D (r ⊗ 0L) A) →
  mapD r ε (δ r 0L x) ≡ subst (λ k → D k A) (⊗-identityʳ r) x
δ-counitʳ (fin n) x = sym (subst≡coeD (fin (n + 0)) (fin n) (⊗-identityʳ (fin n)) x)
δ-counitʳ inf     x = refl

δ-coassoc : ∀ r s t {A : Set} (x : D ((r ⊗ s) ⊗ t) A) →
  mapD r (δ s t) (δ r (s ⊗ t) (subst (λ k → D k A) (⊗-assoc r s t) x))
    ≡ δ r s (δ (r ⊗ s) t x)
δ-coassoc (fin m) (fin n) (fin k) x =
  subst≡coeD (fin ((m + n) + k)) (fin (m + (n + k))) (⊗-assoc (fin m) (fin n) (fin k)) x
δ-coassoc (fin m) (fin n) inf     x = refl
δ-coassoc (fin m) inf     t       x = refl
δ-coassoc inf     s       t       x = refl

-- The boundary comonad is compatible with FORGET-direction degrade.
δ-degrade : ∀ r r′ s s′ {A : Set} (p : r ≤L r′) (q : s ≤L s′)
  (x : D (r ⊗ s) A) →
  degrade r r′ p (mapD r (degrade s s′ q) (δ r s x))
    ≡ δ r′ s′ (degrade (r ⊗ s) (r′ ⊗ s′) (⊗-mono r r′ s s′ p q) x)
δ-degrade (fin m) (fin m′) (fin n) (fin n′) p q x = refl
δ-degrade (fin m) (fin m′) (fin n) inf      p q x = refl
δ-degrade (fin m) (fin m′) inf     (fin n′) p q x = ⊥-elim q
δ-degrade (fin m) (fin m′) inf     inf      p q x = refl
δ-degrade (fin m) inf      s       s′       p q x = refl
δ-degrade inf     (fin m′) s       s′       p q x = ⊥-elim p
δ-degrade inf     inf      s       s′       p q x = refl

----------------------------------------------------------------------
-- V4 — recoverability on the finite fragment.

recover : ∀ n {A : Set} → D (fin n) A → A
recover n x = x

recover-η : ∀ {A : Set} (a : A) → recover 0 (η a) ≡ a
recover-η a = refl

-- Recovery composes with μ as the grades say: fin m ⊗ fin n = fin (m+n).
recover-μ-map : ∀ m n {A : Set} (x : D (fin m) (D (fin n) A)) →
  recover (m + n) (μ (fin m) (fin n) x) ≡ recover m (mapD (fin m) (recover n) x)
recover-μ-map m n x = refl

-- Recovery is invariant under finite degradation.
recover-degrade : ∀ m n {A : Set} (p : fin m ≤L fin n) (x : D (fin m) A) →
  recover n (degrade (fin m) (fin n) p x) ≡ recover m x
recover-degrade m n p x = refl

-- The exact fibre section/retraction (EchoTotalCompletion) lifted through D
-- is the identity after recovery, at every finite grade.
recover-fibre-exact : ∀ n {A B : Set} (f : A → B) (x : D (fin n) A) →
  recover n (mapD (fin n) (decode f) (mapD (fin n) (encode f) x)) ≡ recover n x
recover-fibre-exact n f x = decode-encode f x

-- ... and it commutes with μ: lifting the fibre round trip through a nested
-- finite echo and multiplying agrees with multiplying and lifting.
fibre-μ : ∀ m n {A B : Set} (f : A → B) (x : D (fin m) (D (fin n) A)) →
  μ (fin m) (fin n) (mapD (fin m) (mapD (fin n) (decode f))
      (mapD (fin m) (mapD (fin n) (encode f)) x))
    ≡ mapD (fin (m + n)) (decode f) (mapD (fin (m + n)) (encode f) (μ (fin m) (fin n) x))
fibre-μ m n f x = refl

-- At inf there is no recovery (V3 (b) at grade inf); finiteness is exactly
-- the recoverable fragment, and it is closed under μ (⊗-fin).
