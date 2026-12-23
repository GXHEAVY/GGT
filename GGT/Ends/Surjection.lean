/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.QuasiIsometry
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Surjections on ends

**Source.** Brandon Seward, [necessity in Theorem 3.3](https://arxiv.org/pdf/1104.1231#page=8).
We generalise the spanning subgraph argument to maps with finite fibres,
bounded steps and coarsely dense image. No uniform degree bound is needed.
-/

public section

namespace SimpleGraph

open Set Opposite Filter

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {f : V → W}
  [D.LocallyFinite] (c : D.Connected)

include c

/-- An ultrafilter of vertices escaping finite sets selects a compatible
component at every finite cut. -/
theorem Connected.exists_end_of_escape {ι : Type*} (U : Ultrafilter ι) (x : ι → V)
    (h : ∀ K : Finset V, ∀ᶠ i in U.toFilter, x i ∉ K) :
    ∃ e : D.end, ∀ K : Finset V, ∀ᶠ i in U.toFilter, x i ∈ (e.val (op K)).supp := by
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  have aux (K : Finset V) : ∃ C : D.ComponentCompl K, ∀ᶠ i in U.toFilter, x i ∈ C.supp := by
    have : Finite (D.ComponentCompl K) := componentCompl_finite (G := D) K
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [h K] with i hi
    exact ⟨D.componentComplMk (K := (K : Set V)) hi, D.componentComplMk_mem hi⟩
  choose C hC using aux
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, hC⟩
  intro K L a
  obtain ⟨i, hi, hi'⟩ := ((hC K.unop).and (hC L.unop)).exists
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom a) _).mpr
    (Set.not_disjoint_iff.mpr ⟨x i, hi, hi'⟩)

/-- An end map is onto whenever the image meets every component chosen by
a target end. This conclusion does not require a bound on the steps. -/
theorem Connected.surjective_of_mapsEnd {F : D.end → E.end}
    (hF : ∀ e, MapsEnd f e (F e))
    (hit : ∀ d : E.end, ∀ K : Finset W, ∃ x, f x ∈ (d.val (op K)).supp) :
    Function.Surjective F := by
  classical
  intro d
  choose x hx using hit d
  let U := Ultrafilter.of (atTop : Filter (Finset W))
  have he (K : Finset W) : ∀ᶠ L in U.toFilter, f (x L) ∈ (d.val (op K)).supp := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop K] with L hL
    exact end_subset d hL (hx L)
  have hesc (K : Finset V) : ∀ᶠ L in U.toFilter, x L ∉ K := by
    filter_upwards [he (K.image f)] with L hL
    exact fun h ↦ hL.choose (Finset.mem_image_of_mem _ h)
  obtain ⟨e, h⟩ := c.exists_end_of_escape U x hesc
  refine ⟨e, Subtype.ext ?_⟩
  funext K
  obtain ⟨L, hL⟩ := hF e K.unop
  obtain ⟨i, hi, hi'⟩ := ((h L).and (he K.unop)).exists
  exact (hL hi).choose_spec.symm.trans hi'.choose_spec

variable [E.LocallyFinite] (d : E.Connected)

include d

/-- A proper map with bounded steps and coarsely dense image induces
a surjection on ends. Local finiteness turns finite fibres into properness. -/
theorem Connected.exists_surjective_mapsEnd {r s : ℕ}
    (hf : ∀ y, {x | f x = y}.Finite)
    (ha : ∀ x y, D.Adj x y → E.dist (f x) (f y) ≤ r)
    (hs : ∀ y, ∃ x, E.dist (f x) y ≤ s) :
    ∃ F : D.end → E.end, Function.Surjective F ∧ ∀ e, MapsEnd f e (F e) := by
  classical
  have ball (z : W) (n : ℕ) : {y | E.dist z y ≤ n}.Finite := by
    simpa only [dist_comm (u := z)] using d.finite_closedBall z n
  have far (K : Finset W) : ∃ L : Finset V, ∀ x ∉ L, ∀ z ∈ K, r < E.dist z (f x) := by
    have h := (K.finite_toSet.biUnion fun z _ ↦ ball z r).biUnion fun y _ ↦ hf y
    refine ⟨h.toFinset, fun x hx z hz ↦ lt_of_not_ge fun hn ↦ ?_⟩
    exact hx (h.mem_toFinset.mpr (mem_biUnion (mem_biUnion hz hn) rfl))
  choose F hF using d.exists_mapsEnd (f := f) (fun x y h ↦ ha y x h.symm) far
  refine ⟨F, c.surjective_of_mapsEnd hF ?_, hF⟩
  intro b K
  obtain ⟨y, hy, ho⟩ := (end_component_infinite b K).exists_notMem_finite
    (K.finite_toSet.biUnion fun z _ ↦ ball z s)
  obtain ⟨x, hx⟩ := hs y
  exact ⟨x, d.mem_of_dist_le hy hx fun z hz ↦ lt_of_not_ge fun h ↦ ho (mem_biUnion hz h)⟩

/-- The end count can only decrease. Extended cardinality distinguishes
an infinite end space from a graph without ends. -/
theorem Connected.card_end_le_of_coarselyDense {r s : ℕ}
    (hf : ∀ y, {x | f x = y}.Finite)
    (ha : ∀ x y, D.Adj x y → E.dist (f x) (f y) ≤ r)
    (hs : ∀ y, ∃ x, E.dist (f x) y ≤ s) : ENat.card E.end ≤ ENat.card D.end := by
  obtain ⟨F, hF, _⟩ := c.exists_surjective_mapsEnd d hf ha hs
  obtain ⟨_, h⟩ := hF.hasRightInverse
  exact ENat.card_le_card_of_injective h.injective

end SimpleGraph
