{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- EchoResidueTypestate: a typing discipline for named residue cells.
--
-- `EchoResidueCell` gives the cell-level law (`once-only`) and says that
-- enforced single use "needs an explicit usage discipline".
-- `EchoResidueProtocol` proves at-most-one reversal along one authoritative
-- state trajectory and says that "a runtime or typing discipline must still
-- enforce that assumption". This module is such a typing discipline.
--
-- Setting. Cells are named by an index type `I` and live in a store. A
-- usage program can only arm a named cell, replay-and-consume a named cell,
-- sequence, and choose between two branches. There are no cell-valued
-- expressions, so a program cannot copy a cell: that is how the trajectory
-- assumption is met, by the shape of the language.
--
-- Static state of a cell: `dead`, or `live P` where `P` is a predicate on
-- visible outputs. `live P` says: the cell holds a residue over some
-- output `y` with `P y`. At a join of two branches the states meet:
-- a cell is live after the join only if it is live on both branches, and
-- then it carries the union of the two predicates (a CHOICE of what it may
-- hold). A cell live on one branch only is dead after the join.
--
-- A replay `take i R` claims a property `R` of the recovered input. It is
-- well typed when cell `i` is `live P` and every residue that `P` allows
-- recovers an input with `R`.
--
-- Headlines (module `Discipline`):
--   * `sound`    — a well-typed program run from a store that the context
--                  tracks never faults: no replay of a spent or unarmed
--                  cell, and no recovered input that fails its claim.
--                  The final store is tracked by the final context.
--   * `progress` — such a program has a run that completes.
--   * `choice-take` — two different arms of one cell on two branches,
--                  followed by one replay, is well typed when the claim
--                  holds for both.
--   * matched negatives: a double replay is ill typed and every run of it
--     faults; a replay after a one-sided arm is ill typed and has a
--     faulting run.
--
-- Scope. Proved for this command language only: no loops, no functions,
-- no cells passed as values, no concurrency. Replay returns the STORED
-- input (`takeForReverse`); `replay-is-left-inverse` relates that to an
-- inverse-operation implementation only at the recorded output. Nothing
-- here is a refinement proof of a runtime (007, JtV or any other), and
-- pure Agda values are still not linear.

module EchoResidueTypestate where

open import Level using (Level; _⊔_; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Relation.Nullary using (¬_; yes; no)

open import Echo using (Echo; echo-intro)
open import EchoResidueCell
  using (ResidueCell; holding; spent; takeForReverse; consume; once-only)

------------------------------------------------------------------------
-- Replay against an inverse operation.
------------------------------------------------------------------------

-- If `g` is a left inverse of the step `f`, then replaying a residue over
-- `y` gives exactly `g y`. So an implementation that reverses by applying
-- the inverse operation agrees with replay AT THE RECORDED OUTPUT. It says
-- nothing about applying `g` to a later, different value.
replay-is-left-inverse :
  ∀ {a b} {A : Set a} {B : Set b} (f : A → B) (g : B → A) →
  (∀ x → g (f x) ≡ x) → {y : B} (e : Echo f y) → proj₁ e ≡ g y
replay-is-left-inverse f g g-f (x , fx≡y) = trans (sym (g-f x)) (cong g fx≡y)

------------------------------------------------------------------------
-- The discipline.
------------------------------------------------------------------------

module Discipline
  {a b i : Level} {A : Set a} {B : Set b} (f : A → B)
  {I : Set i} (_≟_ : DecidableEquality I)
  (p r : Level)
  where

  -- Pointwise update of a function on cell names.
  _[_↦_] : ∀ {x} {X : Set x} → (I → X) → I → X → I → X
  (g [ k ↦ v ]) j with k ≟ j
  ... | yes _ = v
  ... | no  _ = g j

  update-same : ∀ {x} {X : Set x} (g : I → X) (k : I) (v : X) →
                (g [ k ↦ v ]) k ≡ v
  update-same g k v with k ≟ k
  ... | yes _  = refl
  ... | no  k≢ = ⊥-elim (k≢ refl)

  -- Dynamic state of a cell name: never armed, or a cell over some output.
  Slot : Set (a ⊔ b)
  Slot = Maybe (Σ B (ResidueCell f))

  Store : Set (i ⊔ a ⊔ b)
  Store = I → Slot

  -- Static state of a cell name.
  data TState : Set (b ⊔ suc p) where
    dead : TState
    live : (P : B → Set p) → TState

  Ctx : Set (i ⊔ b ⊔ suc p)
  Ctx = I → TState

  -- Meet at a join. Live on both sides: the union of the predicates.
  _⊓_ : TState → TState → TState
  dead   ⊓ _      = dead
  live P ⊓ dead   = dead
  live P ⊓ live Q = live (λ y → P y ⊎ Q y)

  dead≢live : ∀ {P} → dead ≡ live P → ⊥
  dead≢live ()

  -- Tracking: a live static state is only ever attached to a holding cell
  -- whose output satisfies the predicate. A dead state promises nothing.
  data _⊩_ : TState → Slot → Set (a ⊔ b ⊔ suc p) where
    dead-any  : ∀ {s} → dead ⊩ s
    live-held : ∀ {P y} (e : Echo f y) → P y → live P ⊩ just (y , holding e)

  _⊨_ : Ctx → Store → Set (i ⊔ a ⊔ b ⊔ suc p)
  Γ ⊨ σ = ∀ j → Γ j ⊩ σ j

  ⊩-⊓ˡ : ∀ {t₁ t₂ s} → t₁ ⊩ s → (t₁ ⊓ t₂) ⊩ s
  ⊩-⊓ˡ {t₂ = t₂}     dead-any        = dead-any
  ⊩-⊓ˡ {t₂ = dead}   (live-held e q) = dead-any
  ⊩-⊓ˡ {t₂ = live Q} (live-held e q) = live-held e (inj₁ q)

  ⊩-⊓ʳ : ∀ {t₁ t₂ s} → t₂ ⊩ s → (t₁ ⊓ t₂) ⊩ s
  ⊩-⊓ʳ {t₁ = dead}   _               = dead-any
  ⊩-⊓ʳ {t₁ = live P} dead-any        = dead-any
  ⊩-⊓ʳ {t₁ = live P} (live-held e q) = live-held e (inj₂ q)

  ⊨-update : ∀ {Γ σ t s} (k : I) → Γ ⊨ σ → t ⊩ s →
             (Γ [ k ↦ t ]) ⊨ (σ [ k ↦ s ])
  ⊨-update k inv ts j with k ≟ j
  ... | yes _ = ts
  ... | no  _ = inv j

  -- What a live state guarantees of the slot it tracks.
  held-take : ∀ {P y c x} → live P ⊩ just (y , c) →
              takeForReverse c ≡ just x → P y × (f x ≡ y)
  held-take (live-held e q) refl = q , proj₂ e

  held-not-spent : ∀ {P y c} → live P ⊩ just (y , c) →
                   takeForReverse c ≡ nothing → ⊥
  held-not-spent (live-held e q) ()

  live-not-unarmed : ∀ {P} → live P ⊩ nothing → ⊥
  live-not-unarmed ()

  -- A live state always tracks a holding cell over an allowed output.
  live-holds : ∀ {P s} → live P ⊩ s →
               Σ B (λ y → Σ (Echo f y) (λ e → (s ≡ just (y , holding e)) × P y))
  live-holds (live-held {y = y} e q) = y , e , refl , q

  ----------------------------------------------------------------------
  -- Usage programs.
  ----------------------------------------------------------------------

  infixr 6 _⨾_
  infixr 5 _∣_

  data Use : Set (i ⊔ a ⊔ suc r) where
    skip : Use
    arm  : I → A → Use                 -- arm a cell from an input
    take : I → (R : A → Set r) → Use   -- replay and consume; claim R
    _⨾_  : Use → Use → Use             -- sequence
    _∣_  : Use → Use → Use             -- either branch may run

  -- Typing. `⊢ u ∶ Γ ⇒ Δ`: from context Γ, program u is safe and ends in Δ.
  data ⊢_∶_⇒_ : Use → Ctx → Ctx → Set (i ⊔ a ⊔ b ⊔ suc p ⊔ suc r) where
    t-skip : ∀ {Γ} → ⊢ skip ∶ Γ ⇒ Γ
    t-arm  : ∀ {Γ k x} (P : B → Set p) → P (f x) →
             ⊢ arm k x ∶ Γ ⇒ (Γ [ k ↦ live P ])
    t-take : ∀ {Γ k P} {R : A → Set r} → Γ k ≡ live P →
             (∀ {y} → P y → (x : A) → f x ≡ y → R x) →
             ⊢ take k R ∶ Γ ⇒ (Γ [ k ↦ dead ])
    t-seq  : ∀ {Γ Δ Θ u v} → ⊢ u ∶ Γ ⇒ Δ → ⊢ v ∶ Δ ⇒ Θ → ⊢ u ⨾ v ∶ Γ ⇒ Θ
    t-alt  : ∀ {Γ Δ₁ Δ₂ u v} → ⊢ u ∶ Γ ⇒ Δ₁ → ⊢ v ∶ Γ ⇒ Δ₂ →
             ⊢ u ∣ v ∶ Γ ⇒ (λ j → Δ₁ j ⊓ Δ₂ j)

  -- Evaluation. A run ends in a store or in a fault. The three faults of
  -- `take` are: the cell was never armed, the cell is spent, and the
  -- recovered input fails the claim. The relation is not claimed total
  -- (`R x` need not be decidable); `progress` gives a completing run for
  -- every well-typed program.
  data Outcome : Set (i ⊔ a ⊔ b) where
    done  : Store → Outcome
    fault : Outcome

  data _⊢_⇓_ : Store → Use → Outcome → Set (i ⊔ a ⊔ b ⊔ suc r) where
    e-skip    : ∀ {σ} → σ ⊢ skip ⇓ done σ
    e-arm     : ∀ {σ k x} →
                σ ⊢ arm k x ⇓ done (σ [ k ↦ just (f x , holding (echo-intro f x)) ])
    e-take    : ∀ {σ k y c x} {R : A → Set r} → σ k ≡ just (y , c) →
                takeForReverse c ≡ just x → R x →
                σ ⊢ take k R ⇓ done (σ [ k ↦ just (y , consume c) ])
    e-wrong   : ∀ {σ k y c x} {R : A → Set r} → σ k ≡ just (y , c) →
                takeForReverse c ≡ just x → ¬ R x →
                σ ⊢ take k R ⇓ fault
    e-spent   : ∀ {σ k y c} {R : A → Set r} → σ k ≡ just (y , c) →
                takeForReverse c ≡ nothing →
                σ ⊢ take k R ⇓ fault
    e-unarmed : ∀ {σ k} {R : A → Set r} → σ k ≡ nothing →
                σ ⊢ take k R ⇓ fault
    e-seq     : ∀ {σ σ′ u v o} → σ ⊢ u ⇓ done σ′ → σ′ ⊢ v ⇓ o → σ ⊢ u ⨾ v ⇓ o
    e-seq-fault : ∀ {σ u v} → σ ⊢ u ⇓ fault → σ ⊢ u ⨾ v ⇓ fault
    e-left    : ∀ {σ u v o} → σ ⊢ u ⇓ o → σ ⊢ u ∣ v ⇓ o
    e-right   : ∀ {σ u v o} → σ ⊢ v ⇓ o → σ ⊢ u ∣ v ⇓ o

  ----------------------------------------------------------------------
  -- Soundness and progress.
  ----------------------------------------------------------------------

  -- A well-typed program, run from a tracked store, never faults, and its
  -- final store is tracked by its final context.
  sound : ∀ {Γ Δ σ u o} → Γ ⊨ σ → ⊢ u ∶ Γ ⇒ Δ → σ ⊢ u ⇓ o →
          Σ Store (λ σ′ → (o ≡ done σ′) × (Δ ⊨ σ′))
  sound {σ = σ} inv t-skip e-skip = σ , refl , inv
  sound inv (t-arm {k = k} {x = x} P q) e-arm =
    _ , refl , ⊨-update k inv (live-held (echo-intro f x) q)
  sound inv (t-take {k = k} Γk agree) (e-take σk tk rx) =
    _ , refl , ⊨-update k inv dead-any
  sound inv (t-take {k = k} Γk agree) (e-wrong σk tk ¬rx)
    with held-take (subst₂ _⊩_ Γk σk (inv k)) tk
  ... | q , fx≡y = ⊥-elim (¬rx (agree q _ fx≡y))
  sound inv (t-take {k = k} Γk agree) (e-spent σk tk) =
    ⊥-elim (held-not-spent (subst₂ _⊩_ Γk σk (inv k)) tk)
  sound inv (t-take {k = k} Γk agree) (e-unarmed σk) =
    ⊥-elim (live-not-unarmed (subst₂ _⊩_ Γk σk (inv k)))
  sound inv (t-seq tu tv) (e-seq eu ev) with sound inv tu eu
  ... | σ₁ , refl , inv₁ = sound inv₁ tv ev
  sound inv (t-seq tu tv) (e-seq-fault eu) with sound inv tu eu
  ... | σ₁ , () , inv₁
  sound inv (t-alt tu tv) (e-left eu) with sound inv tu eu
  ... | σ₁ , eq , inv₁ = σ₁ , eq , (λ j → ⊩-⊓ˡ (inv₁ j))
  sound inv (t-alt tu tv) (e-right ev) with sound inv tv ev
  ... | σ₁ , eq , inv₁ = σ₁ , eq , (λ j → ⊩-⊓ʳ (inv₁ j))

  no-fault : ∀ {Γ Δ σ u} → Γ ⊨ σ → ⊢ u ∶ Γ ⇒ Δ → ¬ (σ ⊢ u ⇓ fault)
  no-fault inv tu eu with sound inv tu eu
  ... | σ₁ , () , inv₁

  -- A well-typed replay finds a holding cell and its claim holds.
  take-progress : ∀ {Γ σ k P} {R : A → Set r} → Γ ⊨ σ → Γ k ≡ live P →
                  (∀ {y} → P y → (x : A) → f x ≡ y → R x) →
                  Σ Store (λ σ′ → σ ⊢ take k R ⇓ done σ′)
  take-progress {σ = σ} {k = k} inv Γk agree
    with σ k in σk | subst₂ _⊩_ Γk refl (inv k)
  ... | just (y , holding e) | live-held .e q =
    _ , e-take σk refl (agree q (proj₁ e) (proj₂ e))

  -- A well-typed program has a run that completes.
  progress : ∀ {Γ Δ σ u} → Γ ⊨ σ → ⊢ u ∶ Γ ⇒ Δ →
             Σ Store (λ σ′ → σ ⊢ u ⇓ done σ′)
  progress {σ = σ} inv t-skip = σ , e-skip
  progress inv (t-arm P q) = _ , e-arm
  progress inv (t-take Γk agree) = take-progress inv Γk agree
  progress inv (t-seq tu tv) with progress inv tu
  ... | σ₁ , eu with sound inv tu eu
  ... | σ₂ , refl , inv₁ with progress inv₁ tv
  ... | σ₃ , ev = σ₃ , e-seq eu ev
  progress inv (t-alt tu tv) with progress inv tu
  ... | σ₁ , eu = σ₁ , e-left eu

  ----------------------------------------------------------------------
  -- Choice.
  ----------------------------------------------------------------------

  -- One cell armed from different inputs on two branches, then replayed
  -- once. Well typed when the claim holds for whatever either arm left.
  choice-take :
    ∀ {Γ k x₁ x₂} {R : A → Set r} (P₁ P₂ : B → Set p) →
    P₁ (f x₁) → P₂ (f x₂) →
    (∀ {y} → P₁ y ⊎ P₂ y → (x : A) → f x ≡ y → R x) →
    Σ Ctx (λ Δ → ⊢ (arm k x₁ ∣ arm k x₂) ⨾ take k R ∶ Γ ⇒ Δ)
  choice-take {Γ = Γ} {k = k} P₁ P₂ q₁ q₂ agree =
    _ , t-seq (t-alt (t-arm P₁ q₁) (t-arm P₂ q₂))
              (t-take (cong₂ _⊓_ (update-same Γ k (live P₁))
                                 (update-same Γ k (live P₂)))
                      agree)

  ----------------------------------------------------------------------
  -- Matched negatives.
  ----------------------------------------------------------------------

  -- A second replay with no arm between is ill typed ...
  double-take-ill-typed :
    ∀ {Γ Δ k} {R R′ : A → Set r} → ¬ (⊢ take k R ⨾ take k R′ ∶ Γ ⇒ Δ)
  double-take-ill-typed {Γ = Γ} {k = k} (t-seq (t-take _ _) (t-take Δk _)) =
    dead≢live (trans (sym (update-same Γ k dead)) Δk)

  -- ... and every run of it faults. The second replay meets the consumed
  -- cell, and `once-only` says a consumed cell does not replay.
  double-take-faults :
    ∀ {σ o k} {R R′ : A → Set r} → σ ⊢ take k R ⨾ take k R′ ⇓ o → o ≡ fault
  double-take-faults (e-seq-fault _) = refl
  double-take-faults {σ = σ} {k = k} (e-seq (e-take {y = y} {c = c} _ _ _) ev)
    with update-same σ k (just (y , consume c))
  ... | same with ev
  ... | e-wrong _ _ _ = refl
  ... | e-spent _ _   = refl
  ... | e-unarmed _   = refl
  ... | e-take σk tk _ with trans (sym same) σk
  ... | refl with trans (sym (once-only c)) tk
  ... | ()

  -- A replay after an arm on one branch only is ill typed from a context
  -- where the cell is dead ...
  one-sided-arm-ill-typed :
    ∀ {Γ Δ k x} {R : A → Set r} → Γ k ≡ dead →
    ¬ (⊢ (arm k x ∣ skip) ⨾ take k R ∶ Γ ⇒ Δ)
  one-sided-arm-ill-typed {Γ = Γ} {k = k} Γk
    (t-seq (t-alt (t-arm P _) t-skip) (t-take Δk _)) =
    dead≢live (trans (sym (cong₂ _⊓_ (update-same Γ k (live P)) Γk)) Δk)

  -- ... and from a store where the cell was never armed it has a run that
  -- faults: the branch that skips.
  one-sided-arm-can-fault :
    ∀ {σ k x} {R : A → Set r} → σ k ≡ nothing →
    σ ⊢ (arm k x ∣ skip) ⨾ take k R ⇓ fault
  one-sided-arm-can-fault σk = e-seq (e-right e-skip) (e-unarmed σk)

------------------------------------------------------------------------
-- A worked instance, so that the statements above are seen inhabited.
------------------------------------------------------------------------

-- The step forgets the second component of a pair of Booleans. It is not
-- injective, so replay needs the stored residue. One cell (named `true`)
-- is armed from `(true , true)` on one branch and `(true , false)` on the
-- other, then replayed once. The claim is that the first component of the
-- recovered input is `true`: the two arms agree on it. They disagree on
-- the second component, and nothing is claimed of it.
module Example-ForgetSecond where

  step : Bool × Bool → Bool
  step = proj₁

  open Discipline step _≟ᵇ_ Level.zero Level.zero public

  first-is-true : Bool × Bool → Set
  first-is-true x = proj₁ x ≡ true

  program : Use
  program = (arm true (true , true) ∣ arm true (true , false))
            ⨾ take true first-is-true

  empty-ctx : Ctx
  empty-ctx _ = dead

  empty-store : Store
  empty-store _ = nothing

  empty-tracked : empty-ctx ⊨ empty-store
  empty-tracked _ = dead-any

  -- The program is well typed from the empty context.
  program-typed : Σ Ctx (λ Δ → ⊢ program ∶ empty-ctx ⇒ Δ)
  program-typed =
    choice-take (λ y → y ≡ true) (λ y → y ≡ true) refl refl agree
    where
      agree : ∀ {y} → (y ≡ true) ⊎ (y ≡ true) → (x : Bool × Bool) →
              proj₁ x ≡ y → first-is-true x
      agree (inj₁ y≡) x fx≡y = trans fx≡y y≡
      agree (inj₂ y≡) x fx≡y = trans fx≡y y≡

  -- Both branches run to completion, recovering different inputs.
  run-left : Σ Store (λ σ′ → empty-store ⊢ program ⇓ done σ′)
  run-left = _ , e-seq (e-left e-arm) (e-take refl refl refl)

  run-right : Σ Store (λ σ′ → empty-store ⊢ program ⇓ done σ′)
  run-right = _ , e-seq (e-right e-arm) (e-take refl refl refl)

  -- No run of it faults.
  program-never-faults : ¬ (empty-store ⊢ program ⇓ fault)
  program-never-faults = no-fault empty-tracked (proj₂ program-typed)

  -- Negative control: a claim the two arms do NOT agree on is refused by
  -- the semantics on one branch, so the same program with that claim has
  -- a faulting run and therefore no typing derivation.
  second-is-true : Bool × Bool → Set
  second-is-true x = proj₂ x ≡ true

  overclaim : Use
  overclaim = (arm true (true , true) ∣ arm true (true , false))
              ⨾ take true second-is-true

  overclaim-faults : empty-store ⊢ overclaim ⇓ fault
  overclaim-faults = e-seq (e-right e-arm) (e-wrong refl refl (λ ()))

  overclaim-ill-typed : ∀ {Δ} → ¬ (⊢ overclaim ∶ empty-ctx ⇒ Δ)
  overclaim-ill-typed t = no-fault empty-tracked t overclaim-faults
