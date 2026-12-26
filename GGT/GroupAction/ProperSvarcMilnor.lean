/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.MetricSvarcMilnor
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Švarc–Milnor for proper cocompact actions

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.2 and proof](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=114).
The images of concentric open balls cover the compact orbit space. One ball
suffices, and a larger compact ball controls the overlaps.
-/

@[expose] public section

namespace Metric

open Set Group MulAction

variable {X : Type*} [MetricSpace X] (G : Type*) [Group G] [MulAction G X]

/-- Compact orbit space gives a bounded set of orbit representatives. -/
theorem exists_ball_cover [ContinuousConstSMul G X] [CompactSpace (orbitRel.Quotient G X)]
    (o : X) : ∃ R : ℝ, ∀ y : X, ∃ (g : G) (x : X), x ∈ ball o R ∧ g • x = y := by
  let q := Quotient.mk (orbitRel G X)
  let U (r : ℝ) := q '' ball o r
  have ho (r) : IsOpen (U r) :=
    isOpenQuotientMap_quotientMk.isOpenMap _ isOpen_ball
  have hc : univ ⊆ ⋃ r, U r := by
    rintro ⟨x⟩ _
    exact mem_iUnion.mpr ⟨dist x o + 1, x, mem_ball.mpr (lt_add_one _), rfl⟩
  have hm : Monotone U := fun _ _ h ↦ image_mono (ball_subset_ball h)
  obtain ⟨R, hR⟩ := isCompact_univ.elim_directed_cover U ho hc hm.directed_le
  refine ⟨R, fun y ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := hR (mem_univ (q y))
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact he.symm))
  exact ⟨g, x, hx, hg⟩

/-- Proper discontinuity makes all fixed-radius overlaps of a bounded set finite. -/
theorem finite_overlap [ProperSpace X] [ProperlyDiscontinuousSMul G X]
    {B : Set X} (hB : Bornology.IsBounded B) (r : ℝ) : (overlap G B r).Finite := by
  have hb : Bornology.IsBounded (withinDist B r) := by
    obtain ⟨R, hR⟩ := isBounded_iff.mp hB
    refine isBounded_iff.mpr ⟨R + (r + r), ?_⟩
    rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩
    rw [dist_comm] at hxa hyb
    exact (dist_triangle4_left a b x y).trans (add_le_add (hR ha hb) (add_le_add hxa hyb))
  have hk := hb.isCompact_closure
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hk hk).subset ?_
  rintro g ⟨x, hx, hg⟩
  exact ⟨g • x, ⟨x, subset_closure hx, rfl⟩, subset_closure hg⟩

universe v

/-- Topological Švarc–Milnor for every finite generating family and every basepoint. -/
theorem GeodesicSpace.svarc_milnor [Nonempty X] [ProperSpace X] [IsIsometricSMul G X]
    [ProperlyDiscontinuousSMul G X] [CompactSpace (orbitRel.Quotient G X)]
    (h : GeodesicSpace X) :
    FG G ∧ ∀ {ι : Type v} [Finite ι] (P : Generators G ι) (x : X),
      P.QuasiIsometryTo (fun g : G ↦ g • x) := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨R, hc⟩ := exists_ball_cover G o
  have hf := finite_overlap G (isBounded_ball (x := o) (r := R)) (2 * 1)
  have hq := h.quasiGeodesicSpace zero_le_one
  obtain ⟨hg, S, _, hs⟩ := hq.svarc_milnor zero_lt_one hc isBounded_ball hf
  have := hf.to_subtype
  exact ⟨hg, fun P x ↦ (S.quasiIsometryTo_iff P _).mp (hs x)⟩

end Metric
