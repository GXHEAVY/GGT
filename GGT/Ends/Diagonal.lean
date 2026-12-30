/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.InfiniteComponents
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Uncountability of an end space without isolated points

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21.A](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246).
We express isolation by agreement on a finite cut and give a diagonal argument
using finiteness of the component sets.
-/

public section

namespace SimpleGraph

open Opposite Filter

variable {V : Type*} {D : SimpleGraph V}

/-- Agreement on a larger cut implies agreement on a smaller one. -/
theorem end_eq_of_subset {e d : D.end} {K L : Finset V} (h : K ⊆ L)
    (he : e.val (op L) = d.val (op L)) : e.val (op K) = d.val (op K) := by
  obtain ⟨x, hx⟩ := (e.val (op L)).nonempty
  have hu := end_subset e h hx
  rw [he] at hx
  exact hu.choose_spec.symm.trans (end_subset d h hx).choose_spec

variable [D.LocallyFinite] (c : D.Connected)

include c

/-- Every family of ends admits a simultaneous ultrafilter limit at all cuts. -/
theorem Connected.exists_ultrafilter_end {α : Type*} (u : Ultrafilter α) (e : α → D.end) :
    ∃ d : D.end, ∀ K : Finset V, ∀ᶠ n in u.toFilter,
      (e n).val (op K) = d.val (op K) := by
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  have hex (K : Finset V) : ∃ C : D.ComponentCompl K,
      ∀ᶠ n in u.toFilter, (e n).val (op K) = C := by
    have : Finite (D.ComponentCompl K) := componentCompl_finite (G := D) K
    exact Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n ↦ ⟨_, rfl⟩)
  choose C hC using hex
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, hC⟩
  intro K L f
  obtain ⟨n, hk, hl⟩ := ((hC K.unop).and (hC L.unop)).exists
  change D.componentComplFunctor.map f (C K.unop) = C L.unop
  rw [← hk, ← hl]
  exact (e n).prop f

/-- Every sequence of ends admits a simultaneous ultrafilter limit at all cuts. -/
theorem Connected.exists_limit_end (e : ℕ → D.end) :
    ∃ d : D.end, ∀ K : Finset V, ∀ᶠ n in (hyperfilter ℕ).toFilter,
      (e n).val (op K) = d.val (op K) :=
  c.exists_ultrafilter_end (hyperfilter ℕ) e

/-- If no finite cut isolates an end, a nonempty end space is uncountable. -/
theorem Connected.uncountable_end_of_no_isolated [Nonempty D.end]
    (h : ∀ (e : D.end) (K : Finset V), ∃ d : D.end, d ≠ e ∧ d.val (op K) = e.val (op K)) :
    Uncountable D.end := by
  classical
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  let U (p : D.end × Finset V) := {d : D.end | d.val (op p.2) = p.1.val (op p.2)}
  have step (n : ℕ) (p : D.end × Finset V) :
      ∃ q : D.end × Finset V, U q ⊆ U p ∧ f n ∉ U q := by
    obtain ⟨d, hne, hd⟩ : ∃ d : D.end, d ≠ f n ∧ d ∈ U p := by
      by_cases he : p.1 = f n
      · rw [← he]
        exact h p.1 p.2
      exact ⟨p.1, he, rfl⟩
    obtain ⟨L, hL⟩ := exists_disjoint_components hne
    refine ⟨(d, p.2 ∪ L), fun x hx ↦ ?_, fun hx ↦ ?_⟩
    · exact (end_eq_of_subset (e := x) (d := d) Finset.subset_union_left hx).trans hd
    · have he := end_eq_of_subset (e := f n) (d := d) Finset.subset_union_right hx
      obtain ⟨x, hu⟩ := (d.val (op L)).nonempty
      exact Set.disjoint_left.mp hL hu (he.symm ▸ hu)
  choose next hsub hout using step
  let p : ℕ → D.end × Finset V := Nat.rec (Classical.arbitrary _, ∅) next
  have hm : Antitone (fun n ↦ U (p n)) := antitone_nat_of_succ_le fun n ↦ hsub n (p n)
  obtain ⟨d, hd⟩ := c.exists_limit_end fun n ↦ (p n).1
  obtain ⟨i, rfl⟩ := hf d
  apply hout i (p i)
  have hev := (eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨j, hj, he⟩ := (hev.and (hd (p (i + 1)).2)).exists
  exact he.symm.trans (hm hj (show (p j).1 ∈ U (p j) from rfl))

end SimpleGraph
