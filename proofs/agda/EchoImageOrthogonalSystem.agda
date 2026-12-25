{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoImageOrthogonalSystem: the image factorisation as one theorem.
--
-- Left class: maps whose echoes are merely inhabited (`MereSurj`).
-- Right class: maps whose echoes are propositions (`PropFibres`).
-- Everything lives in one universe, and is conditional on
--
--   * a propositional truncation, the `TruncInterface` argument of
--     `EchoImageFactorizationProp` (the `--safe` build supplies none);
--   * function extensionality, an explicit argument, used ONLY for
--     contractibility of filler types.
--
-- Nothing is postulated.
--
-- Contents:
--
--   * Class closure: both classes contain half-adjoint equivalences
--     and are closed under composition; `mere-surj-cancel` and
--     `prop-fibres-cancel` are the two cancellation laws.
--   * `module FactorisationUnique`: two (left, right) factorisations
--     of one map are joined by a half-adjoint equivalence compatible
--     with both legs; given funext, that compatible map is
--     unique (its type is contractible).
--   * `OrthogonalFactorisationSystem`: a record with exactly these
--     fields, and `image-ofs`, its instance.
--   * What it says about echoes: `right-fibre↔mere-echo` (over y the
--     image holds "at least one echo of y") and `left-fibre↔echo`
--     (the fibre of the left leg over an image point above y is
--     `Echo f y` itself: the left leg forgets exactly the choice of
--     echo).
--
-- Not claimed: that "is a half-adjoint equivalence" is a proposition
-- (so the uniqueness statement is about the comparison map with its
-- compatibility data, not about its inverse data); anything across
-- universes; any construction of the truncation.
------------------------------------------------------------------------

module EchoImageOrthogonalSystem where

open import Echo                        using (Echo; echo-intro)
open import EchoImageFactorizationProp  using (TruncInterface; module ImageProp)
open import EchoLiftingUniqueness       using (Square; top; bottom; commutes;
                                               Filler; Funext; isContr; IsHAE)
open import EchoLiftingSurjEmb
  using (PropFibres; module SurjEmb; module SurjEmbContr; right-prop-fibres;
         lifts-against-prop-fibres⇒mere-surjective;
         mere-surjections-lift⇒prop-fibres)

open import EchoLiftingUniquenessFunext  using (qinv→hae)

open import Level                using (Level; suc)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Function.Bundles     using (_↔_; mk↔ₛ′)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans; sym)

private
  variable
    ℓ : Level

------------------------------------------------------------------------
-- Path lemmas (no truncation, no funext)

-- In a proposition any two parallel paths agree.
module _ {P : Set ℓ} (prop : (p q : P) → p ≡ q) where
  private
    cancel : ∀ {p q : P} (u : p ≡ q) → refl ≡ trans (sym u) u
    cancel refl = refl

    canon : ∀ {p q : P} (e : p ≡ q) → e ≡ trans (sym (prop p p)) (prop p q)
    canon {p} refl = cancel (prop p p)

  prop⇒paths-unique : ∀ {p q : P} (e e′ : p ≡ q) → e ≡ e′
  prop⇒paths-unique e e′ = trans (canon e) (sym (canon e′))

-- A path in a fibre is a path of points over which the proofs agree.
fibre-path-split :
  {X Y : Set ℓ} (h : X → Y) {v : Y} {p q : Echo h v} → p ≡ q
  → Σ (proj₁ p ≡ proj₁ q) λ e → trans (cong h e) (proj₂ q) ≡ proj₂ p
fibre-path-split h refl = refl , refl

------------------------------------------------------------------------
-- Right class: propositional fibres

-- A map with propositional fibres is injective.
prop-fibres⇒injective :
  {X Y : Set ℓ} {r : X → Y} → PropFibres r
  → ∀ {x x′} → r x ≡ r x′ → x ≡ x′
prop-fibres⇒injective {r = r} emb {x} {x′} k =
  cong proj₁ (emb (r x′) (x , k) (x′ , refl))

-- A map with propositional fibres reflects equality of paths.
module _ {X Y : Set ℓ} {g : X → Y} (eg : PropFibres g) where
  private
    path-of : ∀ {b′ b} (k : b′ ≡ b)
            → _≡_ {A = Echo g (g b)} (b′ , cong g k) (b , refl)
    path-of refl = refl

    proj-path-of : ∀ {b′ b} (k : b′ ≡ b) → cong proj₁ (path-of k) ≡ k
    proj-path-of refl = refl

    alt : ∀ {b′ b} (k′ : b′ ≡ b) {m : g b′ ≡ g b} → m ≡ cong g k′
        → _≡_ {A = Echo g (g b)} (b′ , m) (b , refl)
    alt k′ refl = path-of k′

    proj-alt : ∀ {b′ b} (k′ : b′ ≡ b) {m : g b′ ≡ g b} (u : m ≡ cong g k′)
             → cong proj₁ (alt k′ u) ≡ k′
    proj-alt k′ refl = proj-path-of k′

  prop-fibres⇒cong-injective :
    ∀ {b′ b} (k k′ : b′ ≡ b) → cong g k ≡ cong g k′ → k ≡ k′
  prop-fibres⇒cong-injective {b = b} k k′ u =
    trans (sym (proj-path-of k))
      (trans (cong (cong proj₁)
                (prop⇒paths-unique (eg (g b)) (path-of k) (alt k′ u)))
             (proj-alt k′ u))

-- Half-adjoint equivalences have propositional fibres.
module _ {X Y : Set ℓ} {r : X → Y} (e : IsHAE r) where
  open IsHAE e
  private
    shift : ∀ {x′ x} (h : x′ ≡ x)
          → _≡_ {A = Echo r (r x)} (x , refl) (x′ , cong r h)
    shift refl = refl

    to-centre : ∀ v (p : Echo r v) → p ≡ (inv v , ε v)
    to-centre _ (x , refl) =
      trans (shift (η x)) (cong (inv (r x) ,_) (τ x))

  hae⇒prop-fibres : PropFibres r
  hae⇒prop-fibres v p q = trans (to-centre v p) (sym (to-centre v q))

-- Closed under composition.
module _ {A B C : Set ℓ} {f : A → B} {g : B → C} where

  prop-fibres-∘ : PropFibres f → PropFibres g → PropFibres (λ a → g (f a))
  prop-fibres-∘ ef eg c p q = cong φ (S-prop (ψ p) (ψ q))
    where
    S : Set _
    S = Σ (Echo g c) λ u → Echo f (proj₁ u)

    S-prop : (s s′ : S) → s ≡ s′
    S-prop (u , m) (u′ , m′) = go (eg c u u′) m m′
      where
      go : ∀ {u u′ : Echo g c} → u ≡ u′
         → (m : Echo f (proj₁ u)) (m′ : Echo f (proj₁ u′))
         → _≡_ {A = S} (u , m) (u′ , m′)
      go {u} refl m m′ = cong (u ,_) (ef (proj₁ u) m m′)

    φ : S → Echo (λ a → g (f a)) c
    φ ((_ , k) , (a , q)) = a , trans (cong g q) k

    ψ : Echo (λ a → g (f a)) c → S
    ψ (a , k) = (f a , k) , (a , refl)

  -- Right cancellation: if g ∘ f and g have propositional fibres, so
  -- has f.
  prop-fibres-cancel :
    PropFibres (λ a → g (f a)) → PropFibres g → PropFibres f
  prop-fibres-cancel egf eg b p q = all b q p
    where
    step : ∀ {a₂ a} (h : a₂ ≡ a) (k₂ : f a₂ ≡ f a)
         → trans (cong (λ z → g (f z)) h) refl ≡ cong g k₂
         → _≡_ {A = Echo f (f a)} (a₂ , k₂) (a , refl)
    step {a = a} refl k₂ coh =
      cong (a ,_) (prop-fibres⇒cong-injective eg k₂ refl (sym coh))

    all : ∀ b (q p : Echo f b) → p ≡ q
    all _ (a , refl) (a₂ , k₂) =
      step (proj₁ split) k₂ (proj₂ split)
      where
      split = fibre-path-split (λ z → g (f z))
                (egf (g (f a)) (a₂ , cong g k₂) (a , refl))

------------------------------------------------------------------------
-- Left class: merely inhabited fibres

module LeftClass (T : TruncInterface ℓ) where
  open TruncInterface T

  MereSurj : {A B : Set ℓ} → (A → B) → Set ℓ
  MereSurj {B = B} l = (w : B) → Trunc (Echo l w)

  hae⇒mere-surj : {A B : Set ℓ} {l : A → B} → IsHAE l → MereSurj l
  hae⇒mere-surj e w = ∣ IsHAE.inv e w , IsHAE.ε e w ∣

  module _ {A B C : Set ℓ} {f : A → B} {g : B → C} where

    mere-surj-∘ : MereSurj f → MereSurj g → MereSurj (λ a → g (f a))
    mere-surj-∘ sf sg c = rec is-prop outer (sg c)
      where
      inner : ∀ {b} → g b ≡ c → Echo f b → Trunc (Echo (λ a → g (f a)) c)
      inner p (a , q) = ∣ a , trans (cong g q) p ∣

      outer : Echo g c → Trunc (Echo (λ a → g (f a)) c)
      outer (b , p) = rec is-prop (inner p) (sf b)

    -- Left cancellation.  The hypothesis on f is not needed.
    mere-surj-cancel : MereSurj (λ a → g (f a)) → MereSurj g
    mere-surj-cancel s c = rec is-prop push (s c)
      where
      push : Echo (λ a → g (f a)) c → Trunc (Echo g c)
      push (a , k) = ∣ f a , k ∣

------------------------------------------------------------------------
-- Uniqueness of the factorisation

-- The square comparing a factorisation r₁ ∘ l₁ with another r₂ ∘ l₂.
comparison-square :
  {A I₁ I₂ Y : Set ℓ} (l₁ : A → I₁) (r₁ : I₁ → Y) (l₂ : A → I₂) (r₂ : I₂ → Y)
  → (∀ a → r₁ (l₁ a) ≡ r₂ (l₂ a)) → Square l₁ r₂
comparison-square l₁ r₁ l₂ r₂ agree = record
  { top = l₂ ; bottom = r₁ ; commutes = λ a → sym (agree a) }

module FactorisationUnique
  (T : TruncInterface ℓ)
  {A I₁ I₂ Y : Set ℓ}
  {l₁ : A → I₁} {r₁ : I₁ → Y} {l₂ : A → I₂} {r₂ : I₂ → Y}
  (L₁ : LeftClass.MereSurj T l₁) (R₁ : PropFibres r₁)
  (L₂ : LeftClass.MereSurj T l₂) (R₂ : PropFibres r₂)
  (agree : ∀ a → r₁ (l₁ a) ≡ r₂ (l₂ a)) where

  sq₁₂ : Square l₁ r₂
  sq₁₂ = comparison-square l₁ r₁ l₂ r₂ agree

  sq₂₁ : Square l₂ r₁
  sq₂₁ = comparison-square l₂ r₂ l₁ r₁ (λ a → sym (agree a))

  -- The comparison, with both triangles and their coherence.
  compare : Filler sq₁₂
  compare = SurjEmb.surj-emb-filler T L₁ R₂ sq₁₂

  compare-back : Filler sq₂₁
  compare-back = SurjEmb.surj-emb-filler T L₂ R₁ sq₂₁

  private
    to   = proj₁ compare
    from = proj₁ compare-back
    K₁₂  = proj₁ (proj₂ (proj₂ compare))
    K₂₁  = proj₁ (proj₂ (proj₂ compare-back))

  -- It has a two-sided inverse.
  compare-back-compare : ∀ i → from (to i) ≡ i
  compare-back-compare i =
    prop-fibres⇒injective R₁ (trans (K₂₁ (to i)) (K₁₂ i))

  compare-compare-back : ∀ j → to (from j) ≡ j
  compare-compare-back j =
    prop-fibres⇒injective R₂ (trans (K₁₂ (from j)) (K₂₁ j))

  -- Hence it is a half-adjoint equivalence.
  compare-hae : IsHAE (proj₁ compare)
  compare-hae = qinv→hae to from compare-back-compare compare-compare-back

  -- Given funext, the comparison with its compatibility data is unique.
  compare-unique : Funext ℓ ℓ → isContr (Filler sq₁₂)
  compare-unique ext = SurjEmbContr.surj-emb-orthogonal T ext L₁ R₂ sq₁₂

------------------------------------------------------------------------
-- The record

record OrthogonalFactorisationSystem (ℓ : Level) : Set (suc ℓ) where
  field
    Left  : {A B : Set ℓ} → (A → B) → Set ℓ
    Right : {A B : Set ℓ} → (A → B) → Set ℓ

    -- Every map factors as a Left map followed by a Right map.
    Mid       : {A B : Set ℓ} → (A → B) → Set ℓ
    left-leg  : {A B : Set ℓ} (f : A → B) → A → Mid f
    right-leg : {A B : Set ℓ} (f : A → B) → Mid f → B
    left-leg-Left   : {A B : Set ℓ} (f : A → B) → Left (left-leg f)
    right-leg-Right : {A B : Set ℓ} (f : A → B) → Right (right-leg f)
    factors : {A B : Set ℓ} (f : A → B) → ∀ a → right-leg f (left-leg f a) ≡ f a

    -- Left maps lift uniquely against Right maps.
    orthogonal :
      {A B X Y : Set ℓ} {l : A → B} {r : X → Y} → Left l → Right r
      → (s : Square l r) → isContr (Filler s)

    -- Each class is determined by lifting against the other.
    left-determined :
      {A B : Set ℓ} {l : A → B}
      → ({X Y : Set ℓ} {r : X → Y} → Right r → (s : Square l r) → Filler s)
      → Left l
    right-determined :
      {X Y : Set ℓ} {r : X → Y}
      → ({A B : Set ℓ} {l : A → B} → Left l → (s : Square l r) → Filler s)
      → Right r

    -- Both classes contain the half-adjoint equivalences.
    left-hae  : {A B : Set ℓ} {l : A → B} → IsHAE l → Left l
    right-hae : {A B : Set ℓ} {r : A → B} → IsHAE r → Right r

    -- Both classes are closed under composition.
    left-∘  : {A B C : Set ℓ} {f : A → B} {g : B → C}
            → Left f → Left g → Left (λ a → g (f a))
    right-∘ : {A B C : Set ℓ} {f : A → B} {g : B → C}
            → Right f → Right g → Right (λ a → g (f a))

    -- Cancellation.
    left-cancel  : {A B C : Set ℓ} {f : A → B} {g : B → C}
                 → Left (λ a → g (f a)) → Left f → Left g
    right-cancel : {A B C : Set ℓ} {f : A → B} {g : B → C}
                 → Right (λ a → g (f a)) → Right g → Right f

    -- Two factorisations of one map are joined by a half-adjoint
    -- equivalence compatible with both legs.  (That this map, with
    -- its compatibility data, is unique is `orthogonal`.)
    factor-unique :
      {A I₁ I₂ Y : Set ℓ}
      {l₁ : A → I₁} {r₁ : I₁ → Y} {l₂ : A → I₂} {r₂ : I₂ → Y}
      → Left l₁ → Right r₁ → Left l₂ → Right r₂
      → (agree : ∀ a → r₁ (l₁ a) ≡ r₂ (l₂ a))
      → Σ (Filler (comparison-square l₁ r₁ l₂ r₂ agree)) λ t →
          IsHAE (proj₁ t)

------------------------------------------------------------------------
-- The instance: (merely inhabited fibres, propositional fibres)

image-ofs : TruncInterface ℓ → Funext ℓ ℓ → OrthogonalFactorisationSystem ℓ
image-ofs T ext = record
  { Left  = MereSurj
  ; Right = PropFibres
  ; Mid       = λ f → ImageProp.Image-prop T f
  ; left-leg  = λ f → ImageProp.prop-factor-left T f
  ; right-leg = λ f → ImageProp.prop-factor-right T f
  ; left-leg-Left   = λ f → ImageProp.prop-factor-left-mere-surjective T f
  ; right-leg-Right = λ f → right-prop-fibres T f
  ; factors = λ f → ImageProp.prop-factor-commutes T f
  ; orthogonal = λ L R s → SurjEmbContr.surj-emb-orthogonal T ext L R s
  ; left-determined  = λ {_} {_} {l} lift →
      lifts-against-prop-fibres⇒mere-surjective T l lift
  ; right-determined = λ {_} {_} {r} lift →
      mere-surjections-lift⇒prop-fibres T r lift
  ; left-hae  = hae⇒mere-surj
  ; right-hae = hae⇒prop-fibres
  ; left-∘  = mere-surj-∘
  ; right-∘ = prop-fibres-∘
  ; left-cancel  = λ gf _ → mere-surj-cancel gf
  ; right-cancel = prop-fibres-cancel
  ; factor-unique = λ L₁ R₁ L₂ R₂ agree →
      let module U = FactorisationUnique T L₁ R₁ L₂ R₂ agree in
      U.compare , U.compare-hae
  }
  where open LeftClass T

------------------------------------------------------------------------
-- What this says about echoes

module _ (T : TruncInterface ℓ) {A B : Set ℓ} (f : A → B) where
  open TruncInterface T
  open ImageProp T f

  -- Over y, the image holds exactly "y has at least one echo".
  right-fibre↔mere-echo : ∀ y → Echo prop-factor-right y ↔ Trunc (Echo f y)
  right-fibre↔mere-echo y = mk↔ₛ′ to from (λ _ → refl) from-to
    where
    to : Echo prop-factor-right y → Trunc (Echo f y)
    to ((_ , t) , refl) = t

    from : Trunc (Echo f y) → Echo prop-factor-right y
    from t = (y , t) , refl

    from-to : ∀ p → from (to p) ≡ p
    from-to ((_ , _) , refl) = refl

  -- The left leg forgets exactly the choice of echo: its fibre over an
  -- image point above y is `Echo f y`.
  left-fibre↔echo :
    ∀ y (t : Trunc (Echo f y)) → Echo prop-factor-left (y , t) ↔ Echo f y
  left-fibre↔echo y t = mk↔ₛ′ to from to-from from-to
    where
    to : Echo prop-factor-left (y , t) → Echo f y
    to (a , p) = a , cong proj₁ p

    lift : ∀ {a y′} (q : f a ≡ y′) (t′ : Trunc (Echo f y′))
         → prop-factor-left a ≡ (y′ , t′)
    lift {a} refl t′ = cong (f a ,_) (is-prop ∣ echo-intro f a ∣ t′)

    from : Echo f y → Echo prop-factor-left (y , t)
    from (a , q) = a , lift q t

    proj-lift : ∀ {a y′} (q : f a ≡ y′) (t′ : Trunc (Echo f y′))
              → cong proj₁ (lift q t′) ≡ q
    proj-lift {a} refl t′ = flat (is-prop ∣ echo-intro f a ∣ t′)
      where
      flat : ∀ {u u′ : Trunc (Echo f (f a))} (e : u ≡ u′)
           → cong proj₁ (cong (f a ,_) e) ≡ refl
      flat refl = refl

    to-from : ∀ e → to (from e) ≡ e
    to-from (a , q) = cong (a ,_) (proj-lift q t)

    lift-proj : ∀ {a} {z : Image-prop} (p : prop-factor-left a ≡ z)
              → lift (cong proj₁ p) (proj₂ z) ≡ p
    lift-proj {a} refl =
      cong (cong (f a ,_))
           (prop⇒paths-unique is-prop
              (is-prop ∣ echo-intro f a ∣ ∣ echo-intro f a ∣) refl)

    from-to : ∀ e → from (to e) ≡ e
    from-to (a , p) = cong (a ,_) (lift-proj p)
