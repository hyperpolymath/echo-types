{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoLiftingUniquenessFunext: contractibility of
-- `Filler s` for a half-adjoint equivalence on the left.
--
-- Hypothesis (an explicit module argument, never a postulate): strong
-- function extensionality in contractible-homotopies form,
--   for every dependent f, the type Σ g (f ~ g) is contractible.
--
-- Proved here, all under that one hypothesis:
--   * `funext`                  : pointwise equal functions are equal;
--   * `fibre-contr`, `fibre′-contr` : every homotopy fibre of dependent
--                                 precomposition with a half-adjoint
--                                 equivalence is contractible (both
--                                 orientations of the homotopy);
--   * `diagonal-contr`          : Σ d (d ∘ l ~ top s) is contractible;
--   * `Σ-contr`                 : Σ of contractibles over a contractible
--                                 base is contractible;
--   * `filler-hae-contractible` : for l a half-adjoint equivalence and
--                                 r ANY map, `Filler s` is contractible.
-- Not covered: l given only as a bi-invertible or quasi-invertible map
-- (no conversion to IsHAE is done here); no universe-polymorphic
-- packaging as an orthogonal factorisation system.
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

  ----------------------------------------------------------------------
  -- Step (0'), the same fibre with the homotopy pointing the other way.

  private
    cancel′ : ∀ {ℓ} {T : Set ℓ} {u v w : T} (p : u ≡ v) (q : v ≡ w)
            → trans (sym p) (trans p q) ≡ q
    cancel′ refl q = refl

  module _ {a b p} {A : Set a} {B : Set b} {l : A → B} (e : IsHAE l)
           (P : B → Set p) (t : ∀ z → P (l z)) where

    Fibre′ : Set (a ⊔ b ⊔ p)
    Fibre′ = Σ (∀ w → P w) λ k → ∀ z → t z ≡ k (l z)

    private
      t′ : ∀ w → P w
      t′ = precomp⁻¹ e P t

      pp : ∀ z → t′ (l z) ≡ t z
      pp = precomp-precomp⁻¹ e P t

      Q : (k : ∀ w → P w) → B → Set p
      Q k w = t′ w ≡ k w

      sec : Fibre′ → Σ (∀ w → P w) λ k → ∀ w → t′ w ≡ k w
      sec (k , h) = k , precomp⁻¹ e (Q k) (λ z → trans (pp z) (h z))

      ret : (Σ (∀ w → P w) λ k → ∀ w → t′ w ≡ k w) → Fibre′
      ret (k , g) = k , λ z → trans (sym (pp z)) (g (l z))

      ret-sec : ∀ v → ret (sec v) ≡ v
      ret-sec (k , h) = cong (k ,_) (funext λ z →
        trans (cong (trans (sym (pp z)))
                    (precomp-precomp⁻¹ e (Q k) (λ z → trans (pp z) (h z)) z))
              (cancel′ (pp z) (h z)))

    fibre′-contr : isContr Fibre′
    fibre′-contr = retract-contr sec ret ret-sec (fe t′)

  ----------------------------------------------------------------------
  -- Step (3): Σ of contractibles over a contractible base.

  Σ-contr : ∀ {t u} {T : Set t} {U : T → Set u}
          → isContr T → (∀ v → isContr (U v)) → isContr (Σ T U)
  Σ-contr {T = T} {U} (c , h) cu = (c , proj₁ (cu c)) , λ { (v , w) → go (h v) w }
    where
    go : ∀ {v} → c ≡ v → (w : U v) → (c , proj₁ (cu c)) ≡ (v , w)
    go refl w = cong (c ,_) (proj₂ (cu c) w)

  ----------------------------------------------------------------------
  -- Steps (2) and the result: for l a half-adjoint equivalence and r
  -- any map, every square has a contractible type of fillers.

  module _ {a b x y} {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
           {l : A → B} {r : X → Y} (e : IsHAE l) (s : Square l r) where

    private
      Upper : Set (a ⊔ b ⊔ x)
      Upper = Σ (B → X) λ d → ∀ z → d (l z) ≡ top s z

      Lower : Upper → Set (a ⊔ b ⊔ y)
      Lower (d , H) =
        Σ (∀ w → r (d w) ≡ bottom s w) λ K →
          ∀ z → trans (cong r (H z)) (commutes s z) ≡ K (l z)

      -- Step (2): the lower triangle with its coherence is a fibre.
      lower-contr : ∀ dh → isContr (Lower dh)
      lower-contr (d , H) =
        fibre′-contr e (λ w → r (d w) ≡ bottom s w)
                       (λ z → trans (cong r (H z)) (commutes s z))

      split : Filler s → Σ Upper Lower
      split (d , H , K , c) = (d , H) , (K , c)

      join : Σ Upper Lower → Filler s
      join ((d , H) , (K , c)) = d , H , K , c

    filler-hae-contractible : isContr (Filler s)
    filler-hae-contractible =
      retract-contr split join (λ _ → refl)
                    (Σ-contr (diagonal-contr e s) lower-contr)
