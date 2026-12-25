{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

------------------------------------------------------------------------
-- EchoLiftingSurjEmb: (mere surjections, embeddings) lift.
--
-- Truncation is the `TruncInterface` argument of
-- `EchoImageFactorizationProp`; nothing is postulated and funext
-- appears only as an explicit argument where stated.  All four types
-- live in one universe, as that interface
-- requires.
--
-- Proved:
--   * `surj-emb-filler`: if every fibre of l is merely inhabited and
--     every fibre of r is a proposition, each square has a filler
--     (diagonal, both triangles, coherence).
--   * `surj-emb-diagonal-unique`: the diagonal of ANY filler agrees
--     pointwise with that one.
--   * `image-left-*`, `image-right-*`: both, for the left and
--     right legs of the (-1)-truncated image factorisation.
--
--   * `surj-emb-orthogonal`, `image-left-orthogonal`,
--     `image-right-orthogonal`: the whole `Filler` type is
--     contractible, GIVEN funext as an explicit argument.
--
--   * `lifts-against-prop-fibres⇒mere-surjective`,
--     `mere-surjections-lift⇒prop-fibres`: each class is determined
--     by lifting against the other (existence of fillers suffices).
--
-- The packaged record, closure of the classes under composition and
-- uniqueness of the factorisation are in `EchoImageOrthogonalSystem`.
------------------------------------------------------------------------

module EchoLiftingSurjEmb where

open import Echo                        using (Echo)
open import EchoImageFactorizationProp  using (TruncInterface; module ImageProp)
open import EchoLiftingUniqueness       using (Square; top; bottom; commutes;
                                               Funext; isContr;
                                               Filler)

open import Level                using (Level)
open import Data.Product.Base    using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
                                 using (_≡_; refl; cong; trans; sym; subst)

-- Every fibre is a proposition.
PropFibres : ∀ {ℓ} {X Y : Set ℓ} → (X → Y) → Set ℓ
PropFibres {Y = Y} r = (v : Y) (p q : Echo r v) → p ≡ q

module SurjEmb {ℓ : Level} (T : TruncInterface ℓ)
               {A B X Y : Set ℓ} {l : A → B} {r : X → Y}
               (surj : ∀ w → TruncInterface.Trunc T (Echo l w))
               (emb  : PropFibres r)
               (s : Square l r) where
  open TruncInterface T

  private
    fib : ∀ w → Echo r (bottom s w)
    fib w = rec (emb (bottom s w)) from-pre (surj w)
      where
      from-pre : Echo l w → Echo r (bottom s w)
      from-pre (z , p) = top s z , trans (commutes s z) (cong (bottom s) p)

    paste : ∀ {v} {p q : Echo r v} (e : p ≡ q)
          → trans (cong r (cong proj₁ e)) (proj₂ q) ≡ proj₂ p
    paste refl = refl

    at-l : ∀ z → fib (l z) ≡ (top s z , commutes s z)
    at-l z = emb (bottom s (l z)) (fib (l z)) (top s z , commutes s z)

  surj-emb-filler : Filler s
  surj-emb-filler =
      (λ w → proj₁ (fib w))
    , (λ z → cong proj₁ (at-l z))
    , (λ w → proj₂ (fib w))
    , (λ z → paste (at-l z))

  surj-emb-diagonal-unique :
    (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ surj-emb-filler w
  surj-emb-diagonal-unique (d , _ , K , _) w =
    cong proj₁ (emb (bottom s w) (d w , K w) (fib w))

------------------------------------------------------------------------
-- The (-1)-truncated image factorisation.

module _ {ℓ : Level} (T : TruncInterface ℓ) {A B : Set ℓ} (f : A → B) where
  open TruncInterface T
  open ImageProp T f

  right-prop-fibres : PropFibres prop-factor-right
  right-prop-fibres v ((_ , t) , refl) ((_ , t′) , refl) =
    cong (λ u → (v , u) , refl) (is-prop t t′)

  -- The left leg lifts against every map with propositional fibres.
  module _ {X Y : Set ℓ} {r : X → Y} (emb : PropFibres r)
           (s : Square prop-factor-left r) where
    image-left-filler : Filler s
    image-left-filler =
      SurjEmb.surj-emb-filler T prop-factor-left-mere-surjective emb s

    image-left-diagonal-unique :
      (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ image-left-filler w
    image-left-diagonal-unique =
      SurjEmb.surj-emb-diagonal-unique T prop-factor-left-mere-surjective emb s

  -- Every merely surjective map lifts against the right leg.
  module _ {C D : Set ℓ} {l : C → D} (surj : ∀ w → Trunc (Echo l w))
           (s : Square l prop-factor-right) where
    image-right-filler : Filler s
    image-right-filler = SurjEmb.surj-emb-filler T surj right-prop-fibres s

    image-right-diagonal-unique :
      (t : Filler s) → ∀ w → proj₁ t w ≡ proj₁ image-right-filler w
    image-right-diagonal-unique =
      SurjEmb.surj-emb-diagonal-unique T surj right-prop-fibres s

------------------------------------------------------------------------
-- Full uniqueness: the filler type is contractible, GIVEN function
-- extensionality as an argument (and the truncation interface).

module SurjEmbContr {ℓ : Level} (T : TruncInterface ℓ) (ext : Funext ℓ ℓ)
                    {A B X Y : Set ℓ} {l : A → B} {r : X → Y}
                    (surj : ∀ w → TruncInterface.Trunc T (Echo l w))
                    (emb  : PropFibres r)
                    (s : Square l r) where
  open TruncInterface T

  private
    T1 : Set ℓ
    T1 = ∀ w → Echo r (bottom s w)

    -- Triangle-plus-coherence data between two points of one fibre.
    Q : ∀ {v} (p q : Echo r v) → Set ℓ
    Q p q = Σ (proj₁ p ≡ proj₁ q) λ h →
            trans (cong r h) (proj₂ q) ≡ proj₂ p

    T2 : T1 → Set ℓ
    T2 g = ∀ z → Q (g (l z)) (top s z , commutes s z)

    enc : ∀ {v} {p q : Echo r v} → p ≡ q → Q p q
    enc refl = refl , refl

    dec : ∀ {v} {p q : Echo r v} → Q p q → p ≡ q
    dec {p = _ , _} {q = _ , _} (refl , refl) = refl

    enc-dec : ∀ {v} {p q : Echo r v} (m : Q p q) → enc (dec m) ≡ m
    enc-dec {p = _ , _} {q = _ , _} (refl , refl) = refl

    cancel : ∀ {v} {p q : Echo r v} (u : p ≡ q) → refl ≡ trans (sym u) u
    cancel refl = refl

    path-canon : ∀ {v} {p q : Echo r v} (e : p ≡ q)
               → e ≡ trans (sym (emb v p p)) (emb v p q)
    path-canon {v} {p} refl = cancel (emb v p p)

    Q-prop : ∀ {v} {p q : Echo r v} (m m′ : Q p q) → m ≡ m′
    Q-prop m m′ =
      trans (sym (enc-dec m))
        (trans (cong enc (trans (path-canon (dec m))
                                (sym (path-canon (dec m′)))))
               (enc-dec m′))

    to : Filler s → Σ T1 T2
    to (d , H , K , c) = (λ w → d w , K w) , (λ z → H z , c z)

    from : Σ T1 T2 → Filler s
    from (g , m) = (λ w → proj₁ (g w))
                 , (λ z → proj₁ (m z))
                 , (λ w → proj₂ (g w))
                 , (λ z → proj₂ (m z))

    c0 : Filler s
    c0 = SurjEmb.surj-emb-filler T surj emb s

    all-eq : (t : Σ T1 T2) → to c0 ≡ t
    all-eq (g , m) =
      go (ext (λ w → emb (bottom s w) (proj₁ (to c0) w) (g w))) m
      where
      go : ∀ {g′} (e : proj₁ (to c0) ≡ g′) (m′ : T2 g′) → to c0 ≡ (g′ , m′)
      go refl m′ =
        cong (proj₁ (to c0) ,_) (ext (λ z → Q-prop (proj₂ (to c0) z) (m′ z)))

  -- (merely inhabited fibres) ⊥ (propositional fibres).
  surj-emb-orthogonal : isContr (Filler s)
  surj-emb-orthogonal = c0 , λ t → cong from (all-eq (to t))

------------------------------------------------------------------------
-- The truncated image factorisation is orthogonal in this sense.

module _ {ℓ : Level} (T : TruncInterface ℓ) (ext : Funext ℓ ℓ)
         {A B : Set ℓ} (f : A → B) where
  open TruncInterface T
  open ImageProp T f

  image-left-orthogonal :
    {X Y : Set ℓ} {r : X → Y} → PropFibres r
    → (s : Square prop-factor-left r) → isContr (Filler s)
  image-left-orthogonal emb s =
    SurjEmbContr.surj-emb-orthogonal T ext
      prop-factor-left-mere-surjective emb s

  image-right-orthogonal :
    {C D : Set ℓ} {l : C → D} → (∀ w → Trunc (Echo l w))
    → (s : Square l prop-factor-right) → isContr (Filler s)
  image-right-orthogonal surj s =
    SurjEmbContr.surj-emb-orthogonal T ext surj (right-prop-fibres T f) s

------------------------------------------------------------------------
-- Converse, left class: a map that lifts against every map with
-- propositional fibres has merely inhabited fibres.  Only existence
-- of fillers is used; no funext.

module _ {ℓ : Level} (T : TruncInterface ℓ) {A B : Set ℓ} (l : A → B) where
  open TruncInterface T
  open ImageProp T l

  lifts-against-prop-fibres⇒mere-surjective :
    ({X Y : Set ℓ} {r : X → Y} → PropFibres r
       → (s : Square l r) → Filler s)
    → ∀ w → Trunc (Echo l w)
  lifts-against-prop-fibres⇒mere-surjective lift w =
    subst (λ v → Trunc (Echo l v)) (proj₁ (proj₂ (proj₂ t)) w)
          (proj₂ (proj₁ t w))
    where
    sq : Square l prop-factor-right
    sq = record { top = prop-factor-left ; bottom = λ v → v
                ; commutes = λ _ → refl }
    t : Filler sq
    t = lift (right-prop-fibres T l) sq

------------------------------------------------------------------------
-- Converse, right class: a map against which every map with merely
-- inhabited fibres lifts has propositional fibres.  Only existence of
-- fillers is used; no funext.

module _ {ℓ : Level} (T : TruncInterface ℓ) {X Y : Set ℓ} (r : X → Y) where
  open TruncInterface T
  open ImageProp T r

  mere-surjections-lift⇒prop-fibres :
    ({C D : Set ℓ} {l : C → D} → (∀ w → Trunc (Echo l w))
       → (s : Square l r) → Filler s)
    → PropFibres r
  mere-surjections-lift⇒prop-fibres lift v (x₁ , k₁) (x₂ , k₂) =
    trans (sym (back x₁ k₁))
          (trans (cong G (right-prop-fibres T r v
                            (prop-factor-left x₁ , k₁)
                            (prop-factor-left x₂ , k₂)))
                 (back x₂ k₂))
    where
    sq : Square prop-factor-left r
    sq = record { top = λ x → x ; bottom = prop-factor-right
                ; commutes = λ _ → refl }
    t : Filler sq
    t = lift prop-factor-left-mere-surjective sq
    d = proj₁ t
    H = proj₁ (proj₂ t)
    K = proj₁ (proj₂ (proj₂ t))
    c = proj₂ (proj₂ (proj₂ t))

    G : Echo prop-factor-right v → Echo r v
    G (i , k) = d i , trans (K i) k

    lem : ∀ {x′ x} (h : x′ ≡ x) (K′ : r x′ ≡ r x)
        → trans (cong r h) refl ≡ K′ → (k : r x ≡ v)
        → _≡_ {A = Echo r v} (x′ , trans K′ k) (x , k)
    lem refl _ refl _ = refl

    back : ∀ x (k : r x ≡ v) → G (prop-factor-left x , k) ≡ (x , k)
    back x k = lem (H x) (K (prop-factor-left x)) (c x) k
