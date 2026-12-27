{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

module All where

import Echo.V1
import Echo.Recovery
import Echo.RecoveryExamples
import Echo.Unsectioned
import Echo.UnsectionedSlice2
import Echo.Warrant
import EchoImageFactorizationPropPostulated

open import Echo
open import EchoDisplayed
open import EchoTotalCompletion
open import EchoOrthogonalFactorizationSystem
open import EchoLiftingUniqueness
open import EchoLiftingSurjEmb
open import EchoLiftingUniquenessFunext
open import EchoImageOrthogonalSystem
open import EchoImageFactorization
open import EchoImageFactorizationProp
open import EchoNoSectionGeneric
open import EchoAggregation
open import EchoLossTaxonomy
open import EchoResidueTaxonomy
open import EchoDecorationStructure
open import EchoObservationalEquivalence
import EchoObservationalEquivalenceUniversal  -- linear/affine notes on the universal-property remark (remark stays open)
open import AntiEcho
open import EchoKernel
open import EchoCharacteristic
open import EchoResidue
open import EchoExampleAbsInt
open import EchoExampleParser
open import EchoExampleProvenance
open import EchoExamples

open import EchoChoreo
open import EchoEpistemic
open import EchoLinear
open import EchoAbstractionBarrier
open import EchoLLEncoding
open import EchoGraded
open import EchoTropical
open import AntiEchoTropical
open import AntiEchoTropicalGeneric
open import EchoIntegration
open import EchoCNOBridge
open import EchoReversibilityBridge
open import EchoResidueCell
open import EchoResidueTypestate using
  ( replay-is-left-inverse; module Discipline; module Example-ForgetSecond )

open import EchoApprox
open import EchoApproxInstance
open import EchoCost
open import EchoCostInstance
open import EchoIndexed
open import EchoDecidable
open import EchoSearch
open import EchoSearchInstance
open import EchoSearchExample
open import EchoAccess
open import EchoFiberCount
-- squeakwell recovery ladder (2026-11-09): wires the once-orphan truncation
-- lemma, multi-witness narrowing (R8) and partial sections / guarded fill /
-- restriction fibre (R3, R9, R12). Rocq recheck: verisimdb formal/Recovery.v.
open import EchoTruncation
open import EchoFibreIntersection
open import EchoPartialSection
open import EchoEpistemicResidue
open import EchoRelational
open import EchoCategorical
open import EchoScope
open import EchoOrdinal
open import EchoJanusBridge
open import EchoEphapaxBridge
open import Dyadic
open import DyadicEchoBridge
open import EchoThermodynamics
open import EchoEntropy
open import EchoThermodynamicsFinite
open import EchoThermodynamicsArbitrary
open import EchoThermoCollapseImpossible
open import EchoStabilityTests
open import VecRotation

-- Establishment-plan pillars (docs/echo-types/establishment-plan.adoc).
-- All four are real modules now; R-2026-05-18 narrowed what B and D
-- claim (see docs/retractions.adoc and PROOF-STATUS.adoc).
open import EchoFiberBridge     -- Pillar A (landed)
open import EchoPullback        -- Pillar B
open import EchoGradedComonad   -- Pillar B
open import EchoSeparating      -- Pillar C
open import EchoRelModel        -- Pillar D

-- Pillar F earn-back (docs/echo-types/earn-back-plan.adoc). Wired in
-- on the gate passing (Sequencing pt 4); see docs/retractions.adoc
-- follow-up F-2026-05-18a.
open import EchoPullbackUnivF4  -- Gate F4 PASSED (funext-qualified UP)
open import EchoOFSUnivF5       -- Gate F5-1 PARTIAL (funext-qualified factorisation triangle)
open import EchoOFSUnivF5Diag   -- Gate F5-2 (funext-qualified diagonal lifting)
open import EchoOFSUnivF5Iso    -- Gate F5-3 (funext-qualified factorisation uniqueness up to iso) — F5 FULL PASS

-- Audience moves (Tier 3, per GPT-recommended order). Audience-facing
-- abstract modules — each generalises one concrete example into the
-- shape the audience speaks in.
open import EchoProvenance       -- Provenance loss (generalises EchoExampleProvenance)
open import EchoSecurity         -- Region-exit audit (generalises RegionExitAudit walkthrough)
open import EchoProbabilisticSupport  -- Support tracking (audience-facing sampling)
open import EchoDifferential     -- Perturbation tracking (audience-facing sensitivity)

-- Deniability (2026-06-13). Formalises residue deniability as a
-- first-class property: the collapse/no-section story (perfect case)
-- and the injective/section-exists story (partial case), with the
-- IsConstantOpener boundary tying deniability to the affine mode.
open import EchoDeniability
import EchoDeniabilityExact  -- deniable iff collapses; constant opener iff universally deniable (two-point model)
open import EchoTransaction      -- Transaction rollback safety (issue #174; Security instance)
open import EchoSelectiveProjection  -- σ–π commutativity (issue #176; relational-algebra carrier)
open import EchoHaplotypeCollapsing  -- Haplotype collapsing as Echo fiber (applications/haplotype-collapsing)

-- Narrative deliverable: curated index of "why Echo deserves a name".
open import EchoCanonicalIdentitySuite
open import EchoStepNDModelF2   -- Gate F2 PASSED (StepND second model)
open import EchoGradedComonadF1 -- Gate F1 PASSED (graded comonad on iterated-residue)
open import EchoGradedComonadInterface -- Gate F3 abstract record
open import EchoGradedComonadInstance1 -- Gate F3 instance 1 (F1 at (ℕ, +, 0))
open import EchoGradedComonadInstance2 -- Gate F3 PASSED — instance 2 at (List Tag, ++, [])
open import EchoVariance         -- fibre composition/recovery; no universal categorical verdict
open import EchoLoss             -- Loss grade: ℕ ∪ {∞} as the min-plus semiring + loss order
open import EchoLossVariance     -- V1–V4: retained-residue modality; graded monad home; refutations; boundary comonad

-- Foundation P1: external-fibre triangulation. Echo agrees with the
-- standard library's OWN independently-authored notions
-- (Function.Definitions / Function.Bundles), removing the
-- same-module self-reference flagged by R-2026-05-18 finding 5.
open import EchoFiberTriangulation

open import Ordinal.OmegaMarkers
open import Ordinal.Buchholz.Syntax

-- Foundation contract surface (FOUNDATION_CONTRACT.md): the curated,
-- stable `Echo.*` public interface exported to downstream languages.
-- Index + modality are measure-independent; the measure seam may
-- observe residues without defining the fibre carrier. This is an API
-- separation, not universal non-encodability in resource semantics.
-- See docs/echo-types/echo-kernel-note.adoc.
open import Echo.Index.ThinPoset
open import Echo.Modality.Interface
open import Echo.Modality.Core
open import Echo.Separation.NotResourceInstance
import Echo.Separation.MeasureLossyRefuted  -- unconditional "every measure is lossy" refuted; prop-valued measures lossy
open import Echo.Measure.Interface
open import Echo.Measure.Examples

open import Smoke

-- Foundational corrections and their explicit counterexamples.
import AuditSmoke
