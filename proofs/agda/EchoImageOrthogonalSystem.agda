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
--     of one map are joined by a map with a two-sided inverse,
--     compatible with both legs; given funext, that compatible map is
--     unique (its type is contractible).
--   * `OrthogonalFactorisationSystem`: a record with exactly these
--     fields, and `image-ofs`, its instance.
--   * What it says about echoes: `right-fibre↔mere-echo` (over y the
--     image holds "at least one echo of y") and `left-fibre↔echo`
--     (the fibre of the left leg over an image point above y is
--     `Echo f y` itself: the left leg forgets exactly the choice of
--     echo).
--
-- Not claimed: that "has a two-sided inverse" is a proposition (so the
-- uniqueness statement is about the comparison map with its
-- compatibility data, not about its inverse); anything across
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

open import Level                using (Level; suc)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂; _×_)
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
