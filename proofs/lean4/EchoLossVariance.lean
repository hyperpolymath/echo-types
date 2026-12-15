/-
SPDX-License-Identifier: MPL-2.0
SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

Lean 4 recheck leg (re-proved) of proofs/agda/EchoLoss.agda and
proofs/agda/EchoLossVariance.agda (V1–V4: the variance of the echo grade
over Loss = ℕ ∪ {∞}, min-plus).

PROOF-POLICY section 2: hand re-proof in Lean core, no imports beyond the
prelude, no `sorry`, no new axioms. Each definition restates the Agda
definition it mirrors; each theorem the Agda headline of the matching name.
The statement correspondence and residual differences (notably: Lean's
definitional proof irrelevance for `Prop`, which Agda does not have) are
recorded in proofs/RECHECK-EchoLossVariance.adoc. The closing
`#print axioms` commands must report no axioms.
-/

namespace EchoLossVariance

/-! EchoLoss.agda -/
inductive Loss where
  | fin : Nat → Loss
  | inf : Loss

open Loss

/-- `_⊗_`: + on finite losses, `inf` absorbing. -/
def mul : Loss → Loss → Loss
  | fin m, fin n => fin (m + n)
  | fin _, inf   => inf
  | inf,   _     => inf

/-- `_≤L_`, by recursion on the grades. -/
def le : Loss → Loss → Prop
  | fin m, fin n => m ≤ n
  | fin _, inf   => True
  | inf,   fin _ => False
  | inf,   inf   => True

theorem mulIdentityL : (r : Loss) → mul (fin 0) r = r
  | fin n => congrArg fin (Nat.zero_add n)
  | inf   => rfl

theorem mulIdentityR : (r : Loss) → mul r (fin 0) = r
  | fin n => congrArg fin (Nat.add_zero n)
  | inf   => rfl

theorem mulAssoc : (r s t : Loss) → mul (mul r s) t = mul r (mul s t)
  | fin m, fin n, fin k => congrArg fin (Nat.add_assoc m n k)
  | fin _, fin _, inf   => rfl
  | fin _, inf,   _     => rfl
  | inf,   _,     _     => rfl

theorem leTrans : (r s t : Loss) → le r s → le s t → le r t
  | fin _, fin _, fin _, p, q => Nat.le_trans p q
  | fin _, fin _, inf,   _, _ => True.intro
  | fin _, inf,   fin _, _, q => q.elim
  | fin _, inf,   inf,   _, _ => True.intro
  | inf,   fin _, _,     p, _ => p.elim
  | inf,   inf,   fin _, _, q => q.elim
  | inf,   inf,   inf,   _, _ => True.intro

theorem mulMono : (r r' s s' : Loss) → le r r' → le s s' → le (mul r s) (mul r' s')
  | fin _, fin _, fin _, fin _, p, q => Nat.add_le_add p q
  | fin _, fin _, fin _, inf,   _, _ => True.intro
  | fin _, fin _, inf,   fin _, _, q => q.elim
  | fin _, fin _, inf,   inf,   _, _ => True.intro
  | fin _, inf,   fin _, fin _, _, _ => True.intro
  | fin _, inf,   fin _, inf,   _, _ => True.intro
  | fin _, inf,   inf,   fin _, _, q => q.elim
  | fin _, inf,   inf,   inf,   _, _ => True.intro
  | inf,   fin _, _,     _,     p, _ => p.elim
  | inf,   inf,   _,     _,     _, _ => True.intro

/-! EchoLossVariance.agda — V1 -/
def D (r : Loss) (A : Type) : Type :=
  match r with
  | fin _ => A
  | inf   => Unit

def mapD {A B : Type} : (r : Loss) → (A → B) → D r A → D r B
  | fin _, f, x => f x
  | inf,   _, _ => ()

theorem mapDId {A : Type} : (r : Loss) → (x : D r A) → mapD r (fun a => a) x = x
  | fin _, _ => rfl
  | inf,   _ => rfl

theorem mapDComp {A B C : Type} (g : B → C) (f : A → B) :
    (r : Loss) → (x : D r A) → mapD r (fun a => g (f a)) x = mapD r g (mapD r f x)
  | fin _, _ => rfl
  | inf,   _ => rfl

/-- Agda's `subst (λ k → D k A)`. -/
def castD {A : Type} {r s : Loss} (e : r = s) (x : D r A) : D s A :=
  cast (congrArg (fun k => D k A) e) x

theorem castDFin {A : Type} {m n : Nat} (e : fin m = fin n) (x : D (fin m) A) :
    (castD e x : A) = (x : A) := by
  cases e; rfl

/-! V2 — the graded monad -/
def eta {A : Type} (a : A) : D (fin 0) A := a

def mu {A : Type} : (r s : Loss) → D r (D s A) → D (mul r s) A
  | fin _, fin _, x => x
  | fin _, inf,   _ => ()
  | inf,   _,     _ => ()

theorem muUnitL {A : Type} : (r : Loss) → (x : D r A) →
    castD (mulIdentityL r) (mu (fin 0) r (eta x)) = x
  | fin n, x => castDFin (mulIdentityL (fin n)) x
  | inf,   _ => rfl

theorem muUnitR {A : Type} : (r : Loss) → (x : D r A) →
    castD (mulIdentityR r) (mu r (fin 0) (mapD r eta x)) = x
  | fin _, x => castDFin _ x
  | inf,   _ => rfl

theorem muAssoc {A : Type} : (r s t : Loss) → (x : D r (D s (D t A))) →
    castD (mulAssoc r s t) (mu (mul r s) t (mu r s x)) = mu r (mul s t) (mapD r (mu s t) x)
  | fin m, fin n, fin k, x => castDFin (mulAssoc (fin m) (fin n) (fin k)) x
  | fin _, fin _, inf,   _ => rfl
  | fin _, inf,   _,     _ => rfl
  | inf,   _,     _,     _ => rfl

theorem muNatural {A B : Type} (f : A → B) : (r s : Loss) → (x : D r (D s A)) →
    mu r s (mapD r (mapD s f) x) = mapD (mul r s) f (mu r s x)
  | fin _, fin _, _ => rfl
  | fin _, inf,   _ => rfl
  | inf,   _,     _ => rfl

def degrade {A : Type} : (r s : Loss) → le r s → D r A → D s A
  | fin _, fin _, _, x => x
  | fin _, inf,   _, _ => ()
  | inf,   fin _, h, _ => h.elim
  | inf,   inf,   _, _ => ()

theorem muDegrade {A : Type} : (r r' s s' : Loss) → (p : le r r') → (q : le s s') →
    (x : D r (D s A)) →
    mu r' s' (degrade r r' p (mapD r (degrade s s' q) x))
      = degrade (mul r s) (mul r' s') (mulMono r r' s s' p q) (mu r s x)
  | fin _, fin _, fin _, fin _, _, _, _ => rfl
  | fin _, fin _, fin _, inf,   _, _, _ => rfl
  | fin _, fin _, inf,   fin _, _, q, _ => q.elim
  | fin _, fin _, inf,   inf,   _, _, _ => rfl
  | fin _, inf,   _,     _,     _, _, _ => rfl
  | inf,   fin _, _,     _,     p, _, _ => p.elim
  | inf,   inf,   _,     _,     _, _, _ => rfl

/-! V3 — refutations for any carrier with total erasure -/
structure RecoveryOrdered (E : Loss → Type → Type) where
  counit  : {A : Type} → E (fin 0) A → A
  recover : (r s : Loss) → {A : Type} → le r s → E s A → E r A

theorem noRecoveryOrdered (E : Loss → Type → Type) (erased : E inf Empty) :
    RecoveryOrdered E → False :=
  fun R => (R.counit (R.recover (fin 0) inf True.intro erased)).elim

theorem noAllGradeCounit (E : Loss → Type → Type) (erased : E inf Empty) :
    ((r : Loss) → {A : Type} → E r A → A) → False :=
  fun ε => (ε inf erased).elim

theorem dNoRecoveryOrdered : RecoveryOrdered D → False :=
  noRecoveryOrdered D ()

/-! V3 boundary — D's bare graded comonad is NOT refuted -/
def delta {A : Type} : (r s : Loss) → D (mul r s) A → D r (D s A)
  | fin _, fin _, x => x
  | fin _, inf,   _ => ()
  | inf,   _,     _ => ()

theorem deltaCoassoc {A : Type} : (r s t : Loss) → (x : D (mul (mul r s) t) A) →
    mapD r (delta s t) (delta r (mul s t) (castD (mulAssoc r s t) x))
      = delta r s (delta (mul r s) t x)
  | fin m, fin n, fin k, x => by
    show (castD (A := A) (mulAssoc (fin m) (fin n) (fin k)) x : A) = (x : A)
    exact castDFin (mulAssoc (fin m) (fin n) (fin k)) x
  | fin _, fin _, inf,   _ => rfl
  | fin _, inf,   _,     _ => rfl
  | inf,   _,     _,     _ => rfl

/-! V4 — recoverability on the finite fragment -/
def recover {A : Type} (n : Nat) (x : D (fin n) A) : A := x

theorem recoverMuMap {A : Type} (m n : Nat) (x : D (fin m) (D (fin n) A)) :
    recover (m + n) (mu (fin m) (fin n) x) = recover m (mapD (fin m) (recover n) x) :=
  rfl

/-- Echo.agda: `Echo f y := Σ (x : A), f x ≡ y`. -/
def Echo {A B : Type} (f : A → B) (y : B) : Type :=
  (x : A) ×' (f x = y)

def encode {A B : Type} (f : A → B) (x : A) : (y : B) ×' Echo f y :=
  ⟨f x, ⟨x, rfl⟩⟩

def decode {A B : Type} (f : A → B) (p : (y : B) ×' Echo f y) : A :=
  p.2.1

theorem recoverFibreExact {A B : Type} (n : Nat) (f : A → B) (x : D (fin n) A) :
    recover n (mapD (fin n) (decode f) (mapD (fin n) (encode f) x)) = recover n x :=
  rfl

end EchoLossVariance

#print axioms EchoLossVariance.muUnitL
#print axioms EchoLossVariance.muUnitR
#print axioms EchoLossVariance.muAssoc
#print axioms EchoLossVariance.muNatural
#print axioms EchoLossVariance.muDegrade
#print axioms EchoLossVariance.noRecoveryOrdered
#print axioms EchoLossVariance.noAllGradeCounit
#print axioms EchoLossVariance.dNoRecoveryOrdered
#print axioms EchoLossVariance.deltaCoassoc
#print axioms EchoLossVariance.recoverMuMap
#print axioms EchoLossVariance.recoverFibreExact
