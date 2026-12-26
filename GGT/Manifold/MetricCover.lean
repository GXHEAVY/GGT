/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.CoverAction
public import GGT.Metric.LengthMetric
public import GGT.GroupAction.MetricSvarcMilnor
public import GGT.GroupAction.TopologicalCoupling
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Orbit maps for locally isometric covers

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119).
We use a small compact thickening of a compact set meeting all orbits.
This avoids needing a global compactness theorem for Riemannian balls.
-/

public section

open Metric Group Set MulAction

universe v

variable {E M G : Type*} [MetricSpace E] [MetricSpace M] [Group G] [MulAction G E]
  {p : E → M}

namespace IsQuotientCoveringMap

/-- A deck action for a local isometry of length spaces preserves distances globally. -/
theorem isometric_action (hp : IsQuotientCoveringMap p G)
    (hl : HasLengthMetric E) (hi : PreservesLocalDistances p) : IsIsometricSMul G E := by
  have hloc (g : G) : PreservesLocalDistances (fun x : E ↦ g • x) := by
    intro x
    obtain ⟨U, hu, hx, du⟩ := hi x
    obtain ⟨V, hv, hy, dv⟩ := hi (g • x)
    refine ⟨U ∩ ((g • ·) ⁻¹' V), hu.inter (hv.preimage (hp.continuous_const_smul g)),
      ⟨hx, hy⟩, ?_⟩
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    change dist (g • a) (g • b) = _
    rw [← dv _ ha' _ hb', hp.map_smul, hp.map_smul, du _ ha _ hb]
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ le_antisymm
    (hl.nonexpanding (hloc g) x y) ?_⟩
  simpa using hl.nonexpanding (hloc g⁻¹) (g • x) (g • y)

end IsQuotientCoveringMap

/-- A small enough compact neighbourhood suffices since we can choose
the additive error of the quasi-geodesics. -/
theorem Metric.HasLengthMetric.svarc_milnor (G : Type*) [Group G] [MulAction G E]
    [LocallyCompactSpace E] [Nonempty E] [IsIsometricSMul G E]
    [ProperlyDiscontinuousSMul G E] [CompactSpace (orbitRel.Quotient G E)]
    (hl : HasLengthMetric E) :
    FG G ∧ ∀ {ι : Type v} [Finite ι] (P : Generators G ι) (x : E),
      P.QuasiIsometryTo (fun g : G ↦ g • x) := by
  obtain ⟨K, hk, hm⟩ := exists_compact_meeting_orbits G E
  obtain ⟨δ, hd, ht⟩ := hk.exists_isCompact_cthickening
  have ho : withinDist K (2 * (δ / 2)) ⊆ cthickening δ K := by
    rintro x ⟨y, hy, hxy⟩
    exact mem_cthickening_of_dist_le x y δ K hy (by linarith)
  have hf : (overlap G K (2 * (δ / 2))).Finite := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) ht ht).subset ?_
    rintro g ⟨x, hx, hg⟩
    exact ⟨_, ⟨x, ho hx, rfl⟩, ho hg⟩
  have hc (x : E) : ∃ (g : G) (y : E), y ∈ K ∧ g • y = x := by
    obtain ⟨g, hg⟩ := hm x
    exact ⟨g⁻¹, _, hg, inv_smul_smul _ _⟩
  have hq := hl.quasiGeodesicSpace (half_pos hd)
  obtain ⟨hg, S, _, hs⟩ := hq.svarc_milnor (half_pos hd) hc hk.isBounded hf
  have := hf.to_subtype
  exact ⟨hg, fun P x ↦ (S.quasiIsometryTo_iff P _).mp (hs x)⟩

/-- The result holds for any locally isometric universal cover with a locally
compact, locally path connected length metric upstairs and compact base. -/
theorem IsCoveringMap.fundamental_orbit [CompactSpace M] [SimplyConnectedSpace E]
    [LocallyCompactSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hi : PreservesLocalDistances p) (hl : HasLengthMetric E)
    {b : M} (e : p ⁻¹' {b}) :
    FG (FundamentalGroup M b) ∧
      ∀ {ι : Type v} [Finite ι] (P : Generators (FundamentalGroup M b) ι) (x : E),
        P.QuasiIsometryTo (fun g ↦ hp.fundamentalDeckEquiv hs e g • x) := by
  let a := hp.fundamentalDeckEquiv hs e
  let := MulAction.compHom E a.toMonoidHom
  have hq : IsQuotientCoveringMap p (FundamentalGroup M b) := (hp.deck_quotient hs).reindex a
  have := hq.proper_action
  have := hq.compact_orbits
  have := hq.isometric_action hl hi
  exact hl.svarc_milnor (FundamentalGroup M b)
