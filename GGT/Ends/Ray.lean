/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Properties
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Graph ends from infinite simple paths

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[§9.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=307).
We use Mathlib's compatible choices of components outside all finite vertex sets.
-/

@[expose] public section

namespace SimpleGraph

open Opposite Filter

variable {V : Type*} {D : SimpleGraph V} {K : Set V} {v w : V}

/-- A quantity preserved across edges outside a cut is constant on each component. -/
theorem ComponentCompl.eq_of_mem {X : Type*} (f : V → X)
    (hf : ∀ a b, a ∉ K → b ∉ K → D.Adj a b → f a = f b)
    {C : D.ComponentCompl K} (hv : v ∈ C) (hw : w ∈ C) : f v = f w := by
  obtain ⟨h, rfl⟩ := hv
  obtain ⟨k, e⟩ := hw
  exact congrArg (ComponentCompl.lift (G := D) (K := K) (fun {x} _ ↦ f x)
    (fun {x y} hx hy ↦ hf x y hx hy)) e.symm

/-- An injective ray eventually stays in one component of every finite complement. -/
theorem exists_end_of_ray (r : ℕ → V) (hi : Function.Injective r)
    (ha : ∀ n, D.Adj (r n) (r (n + 1))) :
    ∃ e : D.end, ∀ K : Finset V, ∀ᶠ n in atTop, r n ∈ (e.val (op K)).supp := by
  have hex (K : Finset V) :
      ∃ C : D.ComponentCompl K, ∀ᶠ n in atTop, r n ∈ C := by
    have h : ∀ᶠ n in atTop, r n ∉ (K : Set V) :=
      (hi.tendsto_cofinite.mono_left (le_of_eq Nat.cofinite_eq_atTop.symm)).eventually
        K.finite_toSet.eventually_cofinite_notMem
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨D.componentComplMk (hN N le_rfl), eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => exact D.componentComplMk_mem _
    | succ n hn ih =>
      exact ComponentCompl.mem_of_adj _ _ ih (hN _ (Nat.le_succ_of_le hn)) (ha n)
  choose C hC using hex
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, hC⟩
  intro K L f
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom f) _).mpr
    (Set.not_disjoint_iff.mpr (by
      obtain ⟨n, hn⟩ := ((hC K.unop).and (hC L.unop)).exists
      exact ⟨r n, hn⟩))

/-- Components chosen by an end shrink as the removed set grows. -/
theorem end_subset (e : D.end) {K L : Finset V} (h : K ⊆ L) :
    (e.val (op L)).supp ⊆ (e.val (op K)).supp :=
  (ComponentCompl.hom_eq_iff_le _ (show (K : Set V) ⊆ L from h) _).mp
    (e.prop (CategoryTheory.opHomOfLE h))

/-- Distinct ends eventually choose disjoint components. -/
theorem exists_disjoint_components {e f : D.end} (hne : e ≠ f) :
    ∃ K : Finset V, Disjoint (e.val (op K)).supp (f.val (op K)).supp := by
  by_contra! h
  apply hne
  apply Subtype.ext
  funext K
  obtain ⟨x, ⟨_, hx⟩, ⟨_, hy⟩⟩ := Set.not_disjoint_iff.mp (h K.unop)
  exact hx.symm.trans hy

/-- Mathlib's component infinitude argument works in any vertex universe. -/
theorem end_component_infinite (e : D.end) (K : Finset V) :
    (e.val (op K)).supp.Infinite := by
  apply (e.val (op K)).infinite_iff_in_all_ranges.mpr
  intro M hM
  exact ⟨e.val (op M), e.prop (CategoryTheory.opHomOfLE hM)⟩

theorem isEmpty_end_of_finite (D : SimpleGraph V) [Finite V] : IsEmpty D.end :=
  ⟨fun e ↦ end_component_infinite e ∅ (Set.toFinite _)⟩

end SimpleGraph
