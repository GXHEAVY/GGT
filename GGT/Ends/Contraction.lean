/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Map
public import GGT.Ends.Domination
public import GGT.Ends.Components

/-!
# Ends under contraction of finite connected sets

**Source.** Bürger and Kurkofka,
[Part III, preprint Lemmas 3.5–3.6, pp. 12–13](https://arxiv.org/pdf/2004.00592#page=12),
state the direction bijection and preservation of closure of vertex sets.
We use Mathlib's compatible components and prove both directions for all graphs.
We also compare domination, without putting a topology on the end space.
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V U : Type*} {D : SimpleGraph V} {E : SimpleGraph U} {f : V → U}

/-- Finite nonempty connected branch sets cover the source. Two distinct sets
are adjacent in the target exactly when some source edge joins them. -/
structure IsFiniteContraction (D : SimpleGraph V) (E : SimpleGraph U) (f : V → U) : Prop where
  finite : ∀ u, {x | f x = u}.Finite
  connected : ∀ u, (D.induce {x | f x = u}).Connected
  edge : ∀ ⦃x y⦄, D.Adj x y → E.Adj (f x) (f y) ∨ f x = f y
  lift : ∀ ⦃u v⦄, E.Adj u v → ∃ x y, f x = u ∧ f y = v ∧ D.Adj x y

/-- A finite source cut keeps images away from the target cut. On each
remaining edge the two images lie in the same remaining target component. -/
theorem exists_mapsEnd_of_cuts
    (h : ∀ K : Finset U, ∃ L : Finset V, (∀ x ∉ L, f x ∉ K) ∧
      ∀ x y, x ∉ L → y ∉ L → D.Adj x y → ∀ C : E.ComponentCompl K, f x ∈ C → f y ∈ C)
    (e : D.end) : ∃ d : E.end, MapsEnd f e d := by
  have hex (K : Finset U) : ∃ C : E.ComponentCompl K, ∃ L : Finset V,
      MapsTo f (e.val (op L)).supp C.supp := by
    obtain ⟨L, hl, ha⟩ := h K
    obtain ⟨x, hx⟩ := (e.val (op L)).nonempty
    let C := E.componentComplMk (K := (K : Set U)) (hl x hx.choose)
    refine ⟨C, L, fun y hy ↦ ?_⟩
    have he := ComponentCompl.eq_of_mem (D := D) (K := (L : Set V)) (fun v ↦ f v ∈ C)
      (fun u v hu hv a ↦ propext ⟨ha u v hu hv a C, ha v u hv hu a.symm C⟩) hx hy
    exact he.mp (E.componentComplMk_mem _)
  choose C L hl using hex
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, fun K ↦ ⟨L K, hl K⟩⟩
  intro K M h
  obtain ⟨x, hx, hx'⟩ := end_common_vertex e (L K.unop) (L M.unop)
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom h) _).mpr
    (Set.not_disjoint_iff.mpr ⟨f x, hl _ hx, hl _ hx'⟩)

namespace IsFiniteContraction

variable (h : D.IsFiniteContraction E f)
include h

theorem onto : Function.Surjective f := by
  intro u
  obtain ⟨x⟩ := (h.connected u).nonempty
  exact ⟨x.val, x.property⟩

theorem exists_forward (e : D.end) : ∃ d : E.end, MapsEnd f e d := by
  classical
  apply exists_mapsEnd_of_cuts _ e
  intro K
  have hf := K.finite_toSet.biUnion fun u _ ↦ h.finite u
  have avoid (x) (hx : x ∉ hf.toFinset) : f x ∉ K :=
    fun hk ↦ hx (hf.mem_toFinset.mpr (mem_biUnion hk rfl))
  refine ⟨hf.toFinset, avoid, fun x y _ hy a C hx ↦ ?_⟩
  rcases h.edge a with ha | he
  · exact ComponentCompl.mem_of_adj _ _ hx (avoid y hy) ha
  · exact he ▸ hx

theorem same_component {K : Finset V} {C : D.ComponentCompl K} {x y : V}
    (he : f x = f y) (ha : f x ∉ f '' (K : Set V)) (hx : x ∈ C) : y ∈ C := by
  let A := {v | f v = f x}
  have hn (z : A) : z.val ∉ (K : Set V) := fun hk ↦ ha ⟨_, hk, z.property⟩
  exact ComponentCompl.mem_of_map (h.connected (f x)) (fun z ↦ z.val)
    (fun _ _ a ↦ induce_adj.mp a) hn (x := ⟨x, rfl⟩) hx ⟨y, he.symm⟩

theorem exists_backward {r : U → V} (hr : Function.RightInverse r f) (d : E.end) :
    ∃ e : D.end, MapsEnd r d e := by
  classical
  apply exists_mapsEnd_of_cuts _ d
  intro K
  refine ⟨K.image f, fun u hu hk ↦ hu ?_, fun u v hu hv a C hc ↦ ?_⟩
  · exact Finset.mem_image.mpr ⟨_, hk, hr u⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := h.lift a
  have out {z : V} {i : U} (he : f z = i) (hi : i ∉ K.image f) : f z ∉ f '' (K : Set V) := by
    rintro ⟨w, hw, hw'⟩
    exact hi (Finset.mem_image.mpr ⟨w, hw, hw'.trans he⟩)
  have hc' := h.same_component ((hr u).trans hx.symm) (out (hr u) hu) hc
  have ny : y ∉ (K : Set V) := fun hk ↦ hv (Finset.mem_image.mpr ⟨_, hk, hy⟩)
  exact h.same_component (hy.trans (hr v).symm) (out hy hv)
    (ComponentCompl.mem_of_adj x y hc' ny hxy)

theorem maps_section {r : U → V} (hr : Function.RightInverse r f) (e : D.end) :
    MapsEnd (r ∘ f) e e := by
  classical
  intro K
  have hf := (K.finite_toSet.image f).biUnion fun u _ ↦ h.finite u
  refine ⟨K ∪ hf.toFinset, fun x hx ↦ ?_⟩
  have hk := end_subset e (show K ⊆ K ∪ hf.toFinset from Finset.subset_union_left) hx
  refine h.same_component (hr (f x)).symm ?_ hk
  exact fun he ↦ hx.choose
    (Finset.mem_union_right _ (hf.mem_toFinset.mpr (mem_biUnion he rfl)))

theorem ends_equiv : ∃ F : D.end ≃ E.end, ∀ e, MapsEnd f e (F e) := by
  choose r hr using h.onto
  choose F hF using h.exists_forward
  choose R hR using h.exists_backward (r := r) hr
  have h₁ (e) : R (F e) = e := ((hR _).comp (hF e)).unique (h.maps_section hr e)
  have h₂ (d) : F (R d) = d := by
    apply ((hF _).comp (hR d)).unique
    intro K
    exact ⟨K, fun x hx ↦ by simpa only [Function.comp_apply, hr] using hx⟩
  exact ⟨⟨F, R, h₁, h₂⟩, hF⟩

theorem adherent_iff {e : D.end} {d : E.end} (hm : MapsEnd f e d) (s : Set V) :
    ApproachesEnd s e ↔ ApproachesEnd (f '' s) d := by
  classical
  constructor
  · intro ha L
    obtain ⟨K, hk⟩ := hm L
    obtain ⟨x, hx, hc⟩ := ha K
    exact ⟨f x, mem_image_of_mem _ hx, hk hc⟩
  · intro ha K
    choose r hr using h.onto
    obtain ⟨e', he⟩ := h.exists_backward hr d
    have heq := (he.comp hm).unique (h.maps_section hr e)
    subst e'
    obtain ⟨L, hl⟩ := he K
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := ha (L ∪ K.image f)
    have hx' := hl (end_subset d (show L ⊆ L ∪ K.image f from Finset.subset_union_left) hd)
    refine ⟨x, hx, h.same_component (hr (f x)) ?_ hx'⟩
    rw [hr]
    rintro ⟨w, hw, hw'⟩
    exact hd.choose (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, hw'⟩))

/-- The witness in the branch set is independent of the cut. -/
theorem dominatesEnd_iff_exists {e : D.end} {d : E.end} (hm : MapsEnd f e d) (u : U) :
    DominatesEnd u d ↔ ∃ x, f x = u ∧ DominatesEnd x e := by
  classical
  let A := ⋃ x ∈ {x | f x = u}, D.neighborSet x
  suffices DominatesEnd u d ↔ ApproachesEnd A e by
    rw [this, approachesEnd_iUnion_iff (h.finite u)]
    simp only [mem_ofPred_eq, dominatesEnd_iff]
  rw [dominatesEnd_iff, h.adherent_iff hm]
  constructor
  · intro hd L
    obtain ⟨v, hv, hl⟩ := hd L
    obtain ⟨x, y, hx, hy, ha⟩ := h.lift hv
    exact ⟨v, ⟨y, mem_iUnion₂.mpr ⟨x, hx, ha⟩, hy⟩, hl⟩
  · intro he L
    obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := he (insert u L)
    obtain ⟨x, hx, ha⟩ := mem_iUnion₂.mp hy
    change f x = u at hx
    have hne : f x ≠ f y := fun heq ↦ hl.choose
      (Finset.mem_insert.mpr (Or.inl (heq.symm.trans hx)))
    exact ⟨f y, hx ▸ (h.edge ha).resolve_right hne,
      end_subset d (Finset.subset_insert _ _) hl⟩

theorem dominated_iff {e : D.end} {d : E.end} (hm : MapsEnd f e d) :
    (∃ u, DominatesEnd u d) ↔ ∃ x, DominatesEnd x e := by
  simp_rw [h.dominatesEnd_iff_exists hm]
  exact ⟨fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨_, x, rfl, hx⟩⟩

end IsFiniteContraction
end SimpleGraph
