{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module Echo.V1 where

-- The v1 compatibility surface. Use explicit export lists to keep research
-- additions out of the contract until they have been reviewed.
open import Echo public using
  ( Echo; echo-intro; MapOver; map-over; map-over-id; map-over-comp; map-square
  ; Echo-comp-iso-to; Echo-comp-iso-from
  ; Echo-comp-iso-from-to; Echo-comp-iso-to-from )
open import EchoFiniteResidue public using
  ( ExactRecovery; recovery-separates; recovery-forbids-residue-collision
  ; finite-fibre-bound )
open import EchoEpistemicResidue using (module Retention)
open Retention public using (Factors)
open import Echo.Recovery public using
  ( view; QueryRecovery; as-factor; from-factor; exact→query; identity→exact
  ; query-separates; keep-query; least-view; from-view; Safe; SafeSolution
  ; safe-required; safe-canonical; solution→safe; safe→solution; finite-query-bound )
