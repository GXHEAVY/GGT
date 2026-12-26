/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.Length
public import GGT.Manifold.MetricCover

/-!
# Fundamental groups and Riemannian universal covers

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119).
We take the Riemannian covering as given, with its metric local-isometry
property. The result only needs the Riemannian structure upstairs.
-/

@[expose] public section

open Group Metric Manifold Bundle Set

universe v

namespace Metric

variable {E M : Type*} [MetricSpace E] [MetricSpace M]

/-- A universal covering projection in the metric convention. -/
structure IsUniversalCover (p : E → M) : Prop where
  covering : IsCoveringMap p
  onto : Function.Surjective p
  simplyConnected : SimplyConnectedSpace E
  localIsometry : PreservesLocalDistances p

namespace IsUniversalCover

variable {p : E → M} (hp : IsUniversalCover p)

/-- The identification associated to a chosen lift of the basepoint. -/
noncomputable def deckEquiv [LocallyPathConnectedSpace E] {b : M} (e : p ⁻¹' {b}) :
    FundamentalGroup M b ≃* deck p := by
  have := hp.simplyConnected
  exact hp.covering.fundamentalDeckEquiv hp.onto e

include hp in
theorem fundamental_orbit [CompactSpace M] [LocallyCompactSpace E]
    [LocallyPathConnectedSpace E] (hl : HasLengthMetric E) {b : M} (e : p ⁻¹' {b}) :
    FG (FundamentalGroup M b) ∧
      ∀ {ι : Type v} [Finite ι] (P : Generators (FundamentalGroup M b) ι) (x : E),
        P.QuasiIsometryTo (fun g ↦ hp.deckEquiv e g • x) := by
  have := hp.simplyConnected
  exact hp.covering.fundamental_orbit hp.onto hp.localIsometry hl e

include hp in
theorem quasiIsometricTo [CompactSpace M] [LocallyCompactSpace E]
    [LocallyPathConnectedSpace E] (hl : HasLengthMetric E) (b : M) :
    Group.QuasiIsometricTo (FundamentalGroup M b) E := by
  obtain ⟨x, hx⟩ := hp.onto b
  obtain ⟨hg, h⟩ := hp.fundamental_orbit hl (b := b) ⟨x, hx⟩
  obtain ⟨n, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp hg
  exact ⟨n, P, _, h P x⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F E] [RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsRiemannianManifold 𝓘(ℝ, F) E]

include F in
/-- Every orbit map for every finite generating family, with no restriction
on the choice of point upstairs relative to the lifted basepoint. -/
theorem riemannian_fundamental_orbit [CompactSpace M] {b : M} (e : p ⁻¹' {b}) :
    let := ChartedSpace.locallyPathConnectedSpace F E
    FG (FundamentalGroup M b) ∧
      ∀ {ι : Type v} [Finite ι] (P : Generators (FundamentalGroup M b) ι) (x : E),
        P.QuasiIsometryTo (fun g ↦ hp.deckEquiv e g • x) := by
  let := ChartedSpace.locallyPathConnectedSpace F E
  let := ChartedSpace.locallyCompactSpace F E
  exact hp.fundamental_orbit (IsRiemannianManifold.hasLengthMetric 𝓘(ℝ, F) E) e

end IsUniversalCover

end Metric
