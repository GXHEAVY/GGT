/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.CouplingTopology
public import Mathlib.Tactic.TFAE

/-!
# The dynamic criterion for quasi-isometry

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=124).
The two values at the identity detect properness. A single compact window
meets all orbits for both shifts.
-/

@[expose] public section

open Set Group

namespace MulAction

variable {G H X : Type*} [Group G] [Group H] [TopologicalSpace X]

/-- A continuous coordinate transforming by left multiplication in a discrete
group forces proper discontinuity. -/
theorem proper_of_coordinate [TopologicalSpace G] [DiscreteTopology G] [MulAction G X]
    (f : X → G) (hf : Continuous f) (he : ∀ g : G, ∀ x, f (g • x) = g * f x) :
    ProperlyDiscontinuousSMul G X where
  finite_disjoint_inter_image {K L} hk hl := by
    have h := (hl.image hf).finite_of_discrete.prod (hk.image hf).finite_of_discrete
    refine (h.image fun p ↦ p.1 * p.2⁻¹).subset ?_
    rintro g ⟨_, ⟨x, hx, rfl⟩, hg⟩
    exact ⟨(f (g • x), f x), ⟨⟨_, hg, rfl⟩, ⟨_, hx, rfl⟩⟩, by simp [he]⟩

/-- A compact set meeting all orbits surjects onto the quotient. -/
theorem compactSpace_of_meets [MulAction G X] {K : Set X} (hk : IsCompact K)
    (hm : ∀ x : X, ∃ g : G, g • x ∈ K) : CompactSpace (orbitRel.Quotient G X) := by
  rw [← isCompact_univ_iff]
  have he : Quotient.mk (orbitRel G X) '' K = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨g, hg⟩ := hm x
    exact ⟨_, hg, Quotient.sound (orbitRel_apply.mpr (mem_orbit x g))⟩
  rw [← he]
  exact hk.image continuous_quot_mk

namespace CouplingMaps

attribute [local instance] leftAction rightAction

variable {ι κ : Type*} [TopologicalSpace G] [TopologicalSpace H]
  [DiscreteTopology G] [DiscreteTopology H] {P : Generators G ι} {Q : Generators H κ} {C : ℕ}

omit [DiscreteTopology H] in
theorem continuous_left : ContinuousConstSMul G (Pairs P Q C) := by
  constructor
  intro g
  change Continuous (left g)
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun x ↦ ?_) (continuous_pi fun y ↦ ?_)
  · exact (continuous_apply (g⁻¹ * x)).comp continuous_subtypeVal.fst
  · exact (continuous_of_discreteTopology (f := fun z : G ↦ g * z)).comp
      ((continuous_apply y).comp continuous_subtypeVal.snd)

omit [DiscreteTopology G] in
theorem continuous_right : ContinuousConstSMul H (Pairs P Q C) := by
  constructor
  intro h
  change Continuous (right h)
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun x ↦ ?_) (continuous_pi fun y ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun z : H ↦ h * z)).comp
      ((continuous_apply x).comp continuous_subtypeVal.fst)
  · exact (continuous_apply (h⁻¹ * y)).comp continuous_subtypeVal.snd

variable [Finite ι] [Finite κ]

theorem topologicalCoupling (hne : Nonempty (Pairs P Q C)) :
    TopologicalCoupling G H (Pairs P Q C) := by
  refine ⟨hne, locallyCompact, commute, continuous_left, continuous_right,
    proper_of_coordinate (fun p ↦ p.val.2 1) continuous_coordinates.snd (fun _ _ ↦ rfl),
    proper_of_coordinate (fun p ↦ p.val.1 1) continuous_coordinates.fst (fun _ _ ↦ rfl),
    compactSpace_of_meets (isCompact_window C) ?_,
    compactSpace_of_meets (isCompact_window C) ?_⟩
  · intro p
    let g := (p.val.2 1)⁻¹
    have he : (left g p).val.2 1 = 1 := inv_mul_cancel _
    have h := ((left g p).property 1 1).2
    refine ⟨g, ?_⟩
    change left g p ∈ window P Q C C
    simpa [window, he] using h
  · intro p
    let t := (p.val.1 1)⁻¹
    have he : (right t p).val.1 1 = 1 := inv_mul_cancel _
    have h := ((right t p).property 1 1).1
    refine ⟨t, ?_⟩
    change right t p ∈ window P Q C C
    simpa [window, he] using h

end CouplingMaps

end MulAction

namespace Group

open MulAction

universe u v w

/-- A coupling in the selected universe. -/
def HasSetCoupling (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ (X : Type w) (_ : MulAction G X) (_ : MulAction H X), SetCoupling G H X

/-- A topological coupling in the selected universe. -/
def HasTopologicalCoupling (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ (X : Type w) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : MulAction H X),
    TopologicalCoupling G H X

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem HasTopologicalCoupling.toSet (h : HasTopologicalCoupling.{u, v, w} G H) :
    HasSetCoupling.{u, v, w} G H := by
  obtain ⟨X, _, a, b, h⟩ := h
  exact ⟨X, a, b, h.setCoupling⟩

theorem HasSetCoupling.quasiIsometric [FG G] [FG H] (h : HasSetCoupling.{u, v, w} G H) :
    QuasiIsometric G H := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.quasiIsometric

theorem QuasiIsometric.topologicalCoupling (h : QuasiIsometric G H) :
    HasTopologicalCoupling.{u, v, max u v} G H := by
  obtain ⟨_, _, P, Q, _, hf⟩ := h
  obtain ⟨C, hp⟩ := CouplingMaps.exists_pair P Q hf
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : DiscreteTopology H := ⟨rfl⟩
  exact ⟨CouplingMaps.Pairs P Q C, inferInstance, CouplingMaps.leftAction,
    CouplingMaps.rightAction, CouplingMaps.topologicalCoupling hp⟩

/-- The three conditions are equivalent. The constructed space lives in the
larger of the two group universes. -/
theorem dynamic_criterion [FG G] [FG H] :
    List.TFAE [HasTopologicalCoupling.{u, v, max u v} G H, HasSetCoupling.{u, v, max u v} G H,
      QuasiIsometric G H] := by
  tfae_have 1 → 2 := HasTopologicalCoupling.toSet
  tfae_have 2 → 3 := HasSetCoupling.quasiIsometric
  tfae_have 3 → 1 := QuasiIsometric.topologicalCoupling
  tfae_finish

end Group
