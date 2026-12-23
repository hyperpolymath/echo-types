{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module EchoEpistemicResidue where

open import Echo
open import EchoResidue using (EchoR; echo-to-residue)

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

-- Phase B: epistemic residues (weaker evidence than full witness).
data Magnitude : Set where
  m3 : Magnitude
  m4 : Magnitude

square-mag : Magnitude → ℕ
square-mag m3 = 9
square-mag m4 = 16

data Signed : Set where
  plus : Magnitude → Signed
  minus : Magnitude → Signed

square-signed : Signed → ℕ
square-signed (plus m) = square-mag m
square-signed (minus m) = square-mag m

kappa-mag : Signed → Magnitude
kappa-mag (plus m) = m
kappa-mag (minus m) = m

MagCert : Magnitude → ℕ → Set
MagCert m y = square-mag m ≡ y

square-sound : ∀ s → MagCert (kappa-mag s) (square-signed s)
square-sound (plus _) = refl
square-sound (minus _) = refl

to-epistemic :
  ∀ {y : ℕ} →
  Echo square-signed y → EchoR Magnitude MagCert y
to-epistemic =
  echo-to-residue square-signed kappa-mag MagCert square-sound

echo-plus3 : Echo square-signed 9
echo-plus3 = echo-intro square-signed (plus m3)

echo-minus3 : Echo square-signed 9
echo-minus3 = echo-intro square-signed (minus m3)

plus3≢minus3 : plus m3 ≢ minus m3
plus3≢minus3 ()

echo-plus3≢echo-minus3 : echo-plus3 ≢ echo-minus3
echo-plus3≢echo-minus3 p = plus3≢minus3 (cong proj₁ p)

epistemic-plus3 : EchoR Magnitude MagCert 9
epistemic-plus3 = to-epistemic echo-plus3

epistemic-minus3 : EchoR Magnitude MagCert 9
epistemic-minus3 = to-epistemic echo-minus3

epistemic-collision : epistemic-plus3 ≡ epistemic-minus3
epistemic-collision = refl

-- Residue still supports inference: for visible value 9, only m3 is certified.
epistemic-9-classifies :
  ∀ (e : EchoR Magnitude MagCert 9) → proj₁ e ≡ m3
epistemic-9-classifies (m3 , refl) = refl
epistemic-9-classifies (m4 , ())

no-section-to-epistemic :
  ¬ (Σ (EchoR Magnitude MagCert 9 → Echo square-signed 9)
       (λ raise → ∀ e → raise (to-epistemic e) ≡ e))
no-section-to-epistemic (raise , sec) =
  echo-plus3≢echo-minus3 (trans (sym p-plus3) p-minus3')
  where
    p-plus3 : raise (to-epistemic echo-plus3) ≡ echo-plus3
    p-plus3 = sec echo-plus3

    p-minus3 : raise (to-epistemic echo-minus3) ≡ echo-minus3
    p-minus3 = sec echo-minus3

    p-minus3' : raise (to-epistemic echo-plus3) ≡ echo-minus3
    p-minus3' = trans (cong raise epistemic-collision) p-minus3

strict-epistemic-weakening :
  Σ (Echo square-signed 9 → EchoR Magnitude MagCert 9)
    (λ lower →
      ¬ (Σ (EchoR Magnitude MagCert 9 → Echo square-signed 9)
           (λ raise → ∀ e → raise (lower e) ≡ e)))
strict-epistemic-weakening = to-epistemic , no-section-to-epistemic

-- Comparative retention. Include the visible output in the observation
-- whenever it varies. All laws are pointwise, with no function extensionality.
module Retention where
  open import Data.Product.Base using (_×_)

  variable
    A R S T : Set

  Factors : (A → R) → (A → S) → Set
  Factors {R = R} {S = S} strong weak =
    Σ (R → S) (λ h → ∀ x → h (strong x) ≡ weak x)

  identity : (r : A → R) → Factors r r
  identity r = (λ x → x) , (λ x → refl)

  compose : {r : A → R} {s : A → S} {t : A → T} →
            Factors r s → Factors s t → Factors r t
  compose (h , p) (g , q) =
    (λ z → g (h z)) , (λ x → trans (cong g (p x)) (q x))

  monotone : {r : A → R} {s : A → S} → Factors r s →
             (x y : A) → r x ≡ r y → s x ≡ s y
  monotone (h , p) x y eq =
    trans (sym (p x)) (trans (cong h eq) (p y))

  -- A query is answerable exactly when it factors through the observation.
  preserve : {r : A → R} {s : A → S} {query : A → T} →
             Factors r s → Factors s query → Factors r query
  preserve {r = r} {s = s} {query = q} = compose {r = r} {s = s} {t = q}

  Recover : (A → R) → Set
  Recover r = Factors r (λ x → x)

  recover-all : {r : A → R} → Recover r → (q : A → T) → Factors r q
  recover-all {r = r} rec q = compose {r = r} {s = λ x → x} {t = q} rec (q , (λ x → refl))

  -- A collision refutes any proposed decoder for a separating query.
  lost : {r : A → R} {q : A → T} → (x y : A) →
         r x ≡ r y → q x ≢ q y → ¬ (Factors r q)
  lost {r = r} {q = q} x y eq apart decoder = apart (monotone {r = r} {s = q} decoder x y eq)

  -- Sholes model: fixed payload "a", newline, "b", newline.
  -- Only LF and CRLF are admitted. The two positions are ordered.
  module Sholes where

    data End : Set where
      lf crlf : End

    File : Set
    File = End × End

    normal : File → File
    normal _ = lf , lf

    data Count : Set where
      zeroC oneC twoC : Count

    count : File → Count
    count (lf , lf)     = zeroC
    count (lf , crlf)   = oneC
    count (crlf , lf)   = oneC
    count (crlf , crlf) = twoC

    -- A canonical representative certifies compatibility. For oneC it
    -- cannot tell us which of the two mixed inputs actually occurred.
    representative : Count → File
    representative zeroC = lf , lf
    representative oneC = lf , crlf
    representative twoC = crlf , crlf

    feasible : ∀ c → count (representative c) ≡ c
    feasible zeroC = refl
    feasible oneC = refl
    feasible twoC = refl

    Cert : Count → File → Set
    Cert c y = (count (representative c) ≡ c) × (normal (representative c) ≡ y)

    sound : ∀ x → Cert (count x) (normal x)
    sound x = feasible (count x) , refl

    certified : ∀ {y} → Echo normal y → EchoR Count Cert y
    certified = echo-to-residue normal count Cert sound

    same-certificate : certified (echo-intro normal (lf , crlf)) ≡
                       certified (echo-intro normal (crlf , lf))
    same-certificate = refl

    ordered : File → File
    ordered x = x

    ordered-count : Factors ordered count
    ordered-count = count , (λ x → refl)

    count-normal : Factors count normal
    count-normal = (λ _ → lf , lf) , (λ x → refl)

    round-trip : Recover ordered
    round-trip = identity ordered


    -- The query returns a Bool, so its answer is computational.
    open import Data.Bool.Base using (Bool; true; false)

    isMixed : Count → Bool
    isMixed zeroC = false
    isMixed oneC = true
    isMixed twoC = false

    question : File → Bool
    question x = isMixed (count x)

    count-answers : Factors count question
    count-answers = isMixed , (λ x → refl)

    ordered-answers : Factors ordered question
    ordered-answers = preserve {r = ordered} {s = count} {query = question} ordered-count count-answers

    -- Negative controls: both weakenings are strict.
    normal-loses-count : ¬ (Factors normal count)
    normal-loses-count = lost {r = normal} {q = count}
      (lf , lf) (lf , crlf) refl (λ ())

    normal-loses-mixed : ¬ (Factors normal question)
    normal-loses-mixed = lost {r = normal} {q = question}
      (lf , lf) (lf , crlf) refl (λ ())

    count-loses-order : ¬ (Recover count)
    count-loses-order = lost {r = count} {q = ordered}
      (lf , crlf) (crlf , lf) refl (λ ())

    normal-loses-order : ¬ (Recover normal)
    normal-loses-order = lost {r = normal} {q = ordered}
      (lf , lf) (crlf , crlf) refl (λ ())
