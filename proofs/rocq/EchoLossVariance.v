(* SPDX-License-Identifier: MPL-2.0
   SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

   Rocq recheck leg (re-proved) of proofs/agda/EchoLoss.agda and
   proofs/agda/EchoLossVariance.agda (V1-V4: the variance of the echo grade
   over Loss = N u {inf}, min-plus).

   PROOF-POLICY section 2: hand re-proof, standard library only, no axioms.
   Uniqueness of equality proofs on Loss is derived from its decidable
   equality (Eqdep_dec.UIP_dec, axiom-free), mirroring Agda's Loss-isSet.
   Statement correspondence: proofs/RECHECK-EchoLossVariance.adoc.
   Every Print Assumptions below must report "Closed under the global context". *)

From Coq Require Import PeanoNat Eqdep_dec.

Inductive Loss : Type := fin : nat -> Loss | inf : Loss.

Definition Loss_eq_dec : forall r s : Loss, {r = s} + {r <> s}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Definition mul (r s : Loss) : Loss :=
  match r, s with
  | fin m, fin n => fin (m + n)
  | fin _, inf => inf
  | inf, _ => inf
  end.

Definition le (r s : Loss) : Prop :=
  match r, s with
  | fin m, fin n => m <= n
  | fin _, inf => True
  | inf, fin _ => False
  | inf, inf => True
  end.

Lemma mul_identity_l : forall r, mul (fin 0) r = r.
Proof. destruct r; reflexivity. Qed.

Lemma mul_identity_r : forall r, mul r (fin 0) = r.
Proof. destruct r; simpl; [rewrite Nat.add_0_r|]; reflexivity. Qed.

Lemma mul_assoc : forall r s t, mul (mul r s) t = mul r (mul s t).
Proof.
  destruct r as [m|], s as [n|], t as [k|]; simpl; try reflexivity.
  rewrite Nat.add_assoc; reflexivity.
Qed.

Lemma mul_mono : forall r r' s s', le r r' -> le s s' -> le (mul r s) (mul r' s').
Proof.
  destruct r, r', s, s'; simpl; intros p q; try exact I; try contradiction.
  apply Nat.add_le_mono; assumption.
Qed.

(* V1 *)
Definition D (r : Loss) (A : Type) : Type :=
  match r with fin _ => A | inf => unit end.

Definition mapD (r : Loss) {A B : Type} (f : A -> B) : D r A -> D r B :=
  match r as r0 return D r0 A -> D r0 B with
  | fin _ => f
  | inf => fun _ => tt
  end.

Lemma unit_eq : forall a b : unit, a = b.
Proof. destruct a, b; reflexivity. Qed.

Definition castD {A : Type} {r s : Loss} (e : r = s) (x : D r A) : D s A :=
  eq_rect r (fun k => D k A) x s e.

Lemma castD_fin : forall A m n (e : fin m = fin n) (x : D (fin m) A),
  @castD A (fin m) (fin n) e x = x.
Proof.
  intros A m n e x.
  assert (H : m = n) by (injection e; auto). subst n.
  rewrite (UIP_dec Loss_eq_dec e eq_refl). reflexivity.
Qed.

(* V2 *)
Definition eta {A : Type} (a : A) : D (fin 0) A := a.

Definition mu (r s : Loss) {A : Type} : D r (D s A) -> D (mul r s) A :=
  match r as r0, s as s0 return D r0 (D s0 A) -> D (mul r0 s0) A with
  | fin _, fin _ => fun x => x
  | fin _, inf => fun _ => tt
  | inf, _ => fun _ => tt
  end.

Theorem mu_unit_l : forall r A (x : D r A),
  castD (mul_identity_l r) (mu (fin 0) r (eta x)) = x.
Proof. destruct r; intros A x; [apply castD_fin | apply unit_eq]. Qed.

Theorem mu_unit_r : forall r A (x : D r A),
  castD (mul_identity_r r) (mu r (fin 0) (mapD r eta x)) = x.
Proof. destruct r; intros A x; [apply castD_fin | apply unit_eq]. Qed.

Theorem mu_assoc : forall r s t A (x : D r (D s (D t A))),
  castD (mul_assoc r s t) (mu (mul r s) t (mu r s x))
  = mu r (mul s t) (mapD r (mu s t) x).
Proof.
  destruct r as [m|], s as [n|], t as [k|]; intros A x;
    try apply unit_eq.
  etransitivity; [apply castD_fin | reflexivity].
Qed.

Theorem mu_natural : forall r s A B (f : A -> B) (x : D r (D s A)),
  mu r s (mapD r (mapD s f) x) = mapD (mul r s) f (mu r s x).
Proof. destruct r, s; reflexivity. Qed.

Definition degrade (r s : Loss) {A : Type} : le r s -> D r A -> D s A :=
  match r as r0, s as s0 return le r0 s0 -> D r0 A -> D s0 A with
  | fin _, fin _ => fun _ x => x
  | fin _, inf => fun _ _ => tt
  | inf, fin _ => fun h _ => match h with end
  | inf, inf => fun _ _ => tt
  end.

Theorem mu_degrade : forall r r' s s' A (p : le r r') (q : le s s') (x : D r (D s A)),
  mu r' s' (degrade r r' p (mapD r (degrade s s' q) x))
  = degrade (mul r s) (mul r' s') (mul_mono r r' s s' p q) (mu r s x).
Proof.
  destruct r, r', s, s'; intros A p q x; simpl in p, q;
    try contradiction; try reflexivity; apply unit_eq.
Qed.

(* V3 *)
Record RecoveryOrdered (E : Loss -> Type -> Type) : Type := {
  counit : forall A, E (fin 0) A -> A;
  recov : forall r s A, le r s -> E s A -> E r A
}.

Theorem no_recovery_ordered : forall (E : Loss -> Type -> Type) (erased : E inf Empty_set),
  RecoveryOrdered E -> False.
Proof.
  intros E erased R.
  destruct (counit E R _ (recov E R (fin 0) inf _ I erased)).
Qed.

Theorem no_all_grade_counit : forall (E : Loss -> Type -> Type) (erased : E inf Empty_set),
  (forall r A, E r A -> A) -> False.
Proof. intros E erased eps. destruct (eps inf _ erased). Qed.

Theorem d_no_recovery_ordered : RecoveryOrdered D -> False.
Proof. exact (no_recovery_ordered D tt). Qed.

(* V3 boundary: D's bare graded comonad is NOT refuted *)
Definition delta (r s : Loss) {A : Type} : D (mul r s) A -> D r (D s A) :=
  match r as r0, s as s0 return D (mul r0 s0) A -> D r0 (D s0 A) with
  | fin _, fin _ => fun x => x
  | fin _, inf => fun _ => tt
  | inf, _ => fun _ => tt
  end.

Theorem delta_coassoc : forall r s t A (x : D (mul (mul r s) t) A),
  mapD r (delta s t) (delta r (mul s t) (castD (mul_assoc r s t) x))
  = delta r s (delta (mul r s) t x).
Proof.
  destruct r as [m|], s as [n|], t as [k|]; intros A x;
    try apply unit_eq.
  exact (castD_fin A (m + n + k) (m + (n + k)) (mul_assoc (fin m) (fin n) (fin k)) x).
Qed.

(* V4 *)
Definition recover (n : nat) {A : Type} (x : D (fin n) A) : A := x.

Theorem recover_mu_map : forall m n A (x : D (fin m) (D (fin n) A)),
  recover (m + n) (mu (fin m) (fin n) x) = recover m (mapD (fin m) (recover n) x).
Proof. reflexivity. Qed.

Definition Echo {A B : Type} (f : A -> B) (y : B) : Type := { x : A & f x = y }.

Definition encode {A B : Type} (f : A -> B) (x : A) : { y : B & Echo f y } :=
  existT _ (f x) (existT _ x eq_refl).

Definition decode {A B : Type} (f : A -> B) (p : { y : B & Echo f y }) : A :=
  projT1 (projT2 p).

Theorem recover_fibre_exact : forall n A B (f : A -> B) (x : D (fin n) A),
  recover n (mapD (fin n) (decode f) (mapD (fin n) (encode f) x)) = recover n x.
Proof. reflexivity. Qed.

Print Assumptions mu_unit_l.
Print Assumptions mu_unit_r.
Print Assumptions mu_assoc.
Print Assumptions mu_natural.
Print Assumptions mu_degrade.
Print Assumptions no_recovery_ordered.
Print Assumptions no_all_grade_counit.
Print Assumptions d_no_recovery_ordered.
Print Assumptions delta_coassoc.
Print Assumptions recover_mu_map.
Print Assumptions recover_fibre_exact.
