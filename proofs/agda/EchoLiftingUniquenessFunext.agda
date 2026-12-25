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
--   * `hae-orthogonal`          : the same, as `Orthogonal l r`;
--   * `qinv→hae` (no funext)    : a map with a two-sided inverse is a
--                                 half-adjoint equivalence;
--   * `qinv-orthogonal`         : so any map with a two-sided inverse
--                                 is orthogonal to every map;
--   * `echo-left-orthogonal`    : the instance at `encode f`.
--
-- Plainly: this is the (equivalences, all maps) orthogonal system,
-- which exists for any types.  It says nothing special about echoes;
-- `echo-left-orthogonal` only notes that `encode f` is an equivalence.
--
-- StrongFunext is a hypothesis of the theorems above.  It follows from
-- the parent module's pointwise `Funext` taken at all levels
-- (`funext→strong`, last in this file), which is itself a hypothesis.
------------------------------------------------------------------------

module EchoLiftingUniquenessFunext where

open import Level                using (Level; _⊔_; Setω)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans; sym)
open import EchoTotalCompletion  using (encode)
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

  ----------------------------------------------------------------------
  -- The statement in the parent module's vocabulary: (half-adjoint
  -- equivalences, all maps) is orthogonal, from StrongFunext alone.

  hae-orthogonal : ∀ {a b x y} {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
                   {l : A → B} → IsHAE l → (r : X → Y) → Orthogonal l r
  hae-orthogonal e r s = filler-hae-contractible e s

  -- Applied to the echo factorisation's left map.  This is an instance
  -- of the general fact above and uses nothing particular to echoes.
  echo-left-orthogonal : ∀ {a x y} {A B : Set a} (f : A → B)
                         {X : Set x} {Y : Set y} (r : X → Y)
                       → Orthogonal (encode f) r
  echo-left-orthogonal f r = hae-orthogonal (encode-hae f) r

------------------------------------------------------------------------
-- Any map with a two-sided inverse is a half-adjoint equivalence
-- (the standard adjustment of ε).  No funext.

module _ {a b} {A : Set a} {B : Set b} (l : A → B) (inv : B → A)
         (η : ∀ z → inv (l z) ≡ z) (ε : ∀ w → l (inv w) ≡ w) where

  private
    unitr : ∀ {ℓ} {T : Set ℓ} {u v : T} (p : u ≡ v) → trans p refl ≡ p
    unitr refl = refl

    rcancel : ∀ {ℓ} {T : Set ℓ} {u v w : T} (p q : u ≡ v) (r : v ≡ w)
            → trans p r ≡ trans q r → p ≡ q
    rcancel p q refl h = trans (sym (unitr p)) (trans h (unitr q))

    natId : ∀ {ℓ} {T : Set ℓ} (f : T → T) (H : ∀ t → f t ≡ t) {u v : T} (p : u ≡ v)
          → trans (cong f p) (H v) ≡ trans (H u) p
    natId f H {u} refl = sym (unitr (H u))

    natH : ∀ {ℓ} {T : Set ℓ} (f : T → T) (H : ∀ t → f t ≡ t) (t : T)
         → H (f t) ≡ cong f (H t)
    natH f H t = sym (rcancel (cong f (H t)) (H (f t)) (H t) (natId f H (H t)))

    cc : ∀ {u v : A} (p : u ≡ v)
       → cong l (cong (λ z → inv (l z)) p) ≡ cong (λ w → l (inv w)) (cong l p)
    cc refl = refl

    lc : ∀ {ℓ} {T : Set ℓ} {u v w : T} (E : u ≡ v) (q : v ≡ w) (X : u ≡ w)
       → X ≡ trans E q → q ≡ trans (sym E) X
    lc refl q X h = sym h

    ε′ : ∀ w → l (inv w) ≡ w
    ε′ w = trans (sym (ε (l (inv w)))) (trans (cong l (η (inv w))) (ε w))

    τ′ : ∀ z → cong l (η z) ≡ ε′ (l z)
    τ′ z = lc (ε (l (inv (l z)))) (cong l (η z))
              (trans (cong l (η (inv (l z)))) (ε (l z)))
              (trans (cong (λ m → trans m (ε (l z)))
                           (trans (cong (cong l) (natH (λ z → inv (l z)) η z)) (cc (η z))))
                     (natId (λ w → l (inv w)) ε (cong l (η z))))

  qinv→hae : IsHAE l
  qinv→hae = record { inv = inv ; η = η ; ε = ε′ ; τ = τ′ }

-- So: every map with a two-sided inverse is orthogonal to every map.
qinv-orthogonal : StrongFunext
  → ∀ {a b x y} {A : Set a} {B : Set b} {X : Set x} {Y : Set y}
    (l : A → B) (inv : B → A) → (∀ z → inv (l z) ≡ z) → (∀ w → l (inv w) ≡ w)
  → (r : X → Y) → Orthogonal l r
qinv-orthogonal fe l inv η ε r = hae-orthogonal fe (qinv→hae l inv η ε) r

------------------------------------------------------------------------
-- StrongFunext follows from the parent module's pointwise `Funext`
-- (taken at all levels): Σ g (f ~ g) is a retract of a product of
-- singletons.

funext→strong : (∀ {a b} → Funext a b) → StrongFunext
funext→strong ext {A = A} {B} f =
  retract-contr sec ret (λ _ → refl)
    ((λ z → f z , refl) , λ φ → ext (λ z → sing (φ z)))
  where
  Pts : Set _
  Pts = ∀ z → Σ (B z) λ y → f z ≡ y
  sec : (Σ ((z : A) → B z) λ g → ∀ z → f z ≡ g z) → Pts
  sec (g , H) z = g z , H z
  ret : Pts → Σ ((z : A) → B z) λ g → ∀ z → f z ≡ g z
  ret φ = (λ z → proj₁ (φ z)) , (λ z → proj₂ (φ z))
  sing : ∀ {z} (p : Σ (B z) λ y → f z ≡ y) → (f z , refl) ≡ p
  sing (_ , refl) = refl
