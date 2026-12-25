{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoLiftingUniquenessFunext: steps towards contractibility of
-- `Filler s` for a half-adjoint equivalence on the left.
--
-- Hypothesis (an explicit module argument, never a postulate): strong
-- function extensionality in contractible-homotopies form,
--   for every dependent f, the type Σ g (f ~ g) is contractible.
--
-- Proved here:
--   * `funext`            : pointwise equal functions are equal;
--   * `fibre-contr`       : step (0), every homotopy fibre
--                           Σ k (precomp k ~ t) is contractible;
--   * `diagonal-contr`    : step (1), Σ d (d ∘ l ~ top s) is
--                           contractible.
-- NOT proved here: steps (2) and (3), so contractibility of the whole
-- `Filler s` for a general half-adjoint equivalence is still open.
------------------------------------------------------------------------

module EchoLiftingUniquenessFunext where

open import Level                using (Level; _⊔_; Setω)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans; sym)
open import EchoLiftingUniqueness

-- Strong function extensionality, contractible-homotopies form.
StrongFunext : Setω
StrongFunext = ∀ {a b} {A : Set a} {B : A → Set b} (f : (z : A) → B z)
             → isContr (Σ ((z : A) → B z) λ g → ∀ z → f z ≡ g z)

-- Contractibility passes along retracts.
retract-contr : ∀ {t u} {T : Set t} {U : Set u}
                (s : U → T) (r : T → U) → (∀ v → r (s v) ≡ v)
              → isContr T → isContr U
retract-contr s r rs (c , h) = r c , λ v → trans (cong r (h (s v))) (rs v)

module _ (fe : StrongFunext) where

  funext : ∀ {a b} {A : Set a} {B : A → Set b} {f g : (z : A) → B z}
         → (∀ z → f z ≡ g z) → f ≡ g
  funext {f = f} {g} H =
    cong proj₁ (trans (sym (proj₂ (fe f) (f , λ _ → refl))) (proj₂ (fe f) (g , H)))

  private
    cancel : ∀ {ℓ} {T : Set ℓ} {u v w : T} (p : u ≡ v) (q : w ≡ v)
           → trans (sym (trans p (sym q))) p ≡ q
    cancel refl refl = refl

  ----------------------------------------------------------------------
  -- Step (0): fibres of dependent precomposition are contractible.

  module _ {a b p} {A : Set a} {B : Set b} {l : A → B} (e : IsHAE l)
           (P : B → Set p) (t : ∀ z → P (l z)) where

    Fibre : Set (a ⊔ b ⊔ p)
    Fibre = Σ (∀ w → P w) λ k → ∀ z → k (l z) ≡ t z

    private
      t′ : ∀ w → P w
      t′ = precomp⁻¹ e P t

      pp : ∀ z → t′ (l z) ≡ t z
      pp = precomp-precomp⁻¹ e P t

      Sing : Set (b ⊔ p)
      Sing = Σ (∀ w → P w) λ k → ∀ w → t′ w ≡ k w

      Q : (k : ∀ w → P w) → B → Set p
      Q k w = t′ w ≡ k w

      sec : Fibre → Sing
      sec (k , h) = k , precomp⁻¹ e (Q k) (λ z → trans (pp z) (sym (h z)))

      ret : Sing → Fibre
      ret (k , g) = k , λ z → trans (sym (g (l z))) (pp z)

      ret-sec : ∀ v → ret (sec v) ≡ v
      ret-sec (k , h) = cong (k ,_) (funext λ z →
        trans (cong (λ q → trans (sym q) (pp z))
                    (precomp-precomp⁻¹ e (Q k) (λ z → trans (pp z) (sym (h z))) z))
              (cancel (pp z) (h z)))

    fibre-contr : isContr Fibre
    fibre-contr = retract-contr sec ret ret-sec (fe t′)

  ----------------------------------------------------------------------
  -- Step (1): the diagonal with its upper triangle is unique.

  module _ {a b x y} {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
           {l : A → B} {r : X → Y} (e : IsHAE l) (s : Square l r) where

    diagonal-contr : isContr (Σ (B → X) λ d → ∀ z → d (l z) ≡ top s z)
    diagonal-contr = fibre-contr e (λ _ → X) (top s)
