/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.UniversalCover

/-!
# Orbit maps of the fundamental group

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119).
The point used for the orbit map is independent of the lift of the basepoint.
-/

open Manifold Bundle Group Metric

variable {M E F : Type*} [MetricSpace M] [MetricSpace E] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F E] [RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsRiemannianManifold 𝓘(ℝ, F) E] {p : E → M} (hp : IsUniversalCover p)

include F hp

example (b : M) : FG (FundamentalGroup M b) := by
  obtain ⟨x, hx⟩ := hp.onto b
  exact (IsUniversalCover.riemannian_fundamental_orbit.{0} hp F (b := b) ⟨x, hx⟩).1

example {b : M} (e : p ⁻¹' {b}) {ι : Type*} [Finite ι]
    (P : Generators (FundamentalGroup M b) ι) (x : E) :
    let := P.normedGroup
    let := ChartedSpace.locallyPathConnectedSpace F E
    QuasiIsometry (fun g ↦ hp.deckEquiv e g • x) :=
  (hp.riemannian_fundamental_orbit F e).2 P x
