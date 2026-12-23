/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Combinatorics.ParentForest
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Disjoint perfect matchings in a forest

**Source.** F. M. Schneider, [Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
We give a different way to obtain regular degree. Match the two colour classes
separately for each child label, keeping only edges of the parent forest.
-/

public section

namespace SimpleGraph

open Function

variable {X : Type*}

/-- An injective map switching a bipartition contains a perfect matching
among its undirected edges. -/
theorem exists_involution_of_switch (s : Set X) {g : X → X} (hi : Injective g)
    (hs : ∀ x, g x ∈ s ↔ x ∉ s) :
    ∃ m : X → X, Involutive m ∧ ∀ x, g x = m x ∨ g (m x) = x := by
  classical
  let p : s → ↥(sᶜ) := fun x ↦ ⟨g x, fun h ↦ (hs x).mp h x.property⟩
  let q : ↥(sᶜ) → s := fun y ↦ ⟨g y, (hs y).mpr y.property⟩
  have hp : Injective p := fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h))
  have hq : Injective q := fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h))
  obtain ⟨v, hv, hr⟩ := Function.Embedding.schroeder_bernstein_of_rel hp hq
    (fun x y ↦ g x = y.val ∨ g y = x.val) (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl)
  let e := Equiv.ofBijective v hv
  have he (x : s) : g x = (e x).val ∨ g (e x) = x.val := hr x
  let m (x : X) := if h : x ∈ s then (e ⟨x, h⟩).val else (e.symm ⟨x, h⟩).val
  have hm (x : s) : m x = (e x).val := dite_eq_left x.property
  have hn (y : ↥(sᶜ)) : m y = (e.symm y).val := dite_eq_right y.property
  refine ⟨m, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : x ∈ s
    · rw [hm ⟨x, h⟩, hn, e.symm_apply_apply]
    · rw [hn ⟨x, h⟩, hm, e.apply_symm_apply]
  · by_cases h : x ∈ s
    · rw [hm ⟨x, h⟩]
      exact he ⟨x, h⟩
    · have hx := (he (e.symm ⟨x, h⟩)).symm
      rw [e.apply_symm_apply] at hx
      rw [hn ⟨x, h⟩]
      exact hx

/-- In a forest, any injection moving each point to a neighbour contains
a perfect matching. -/
theorem IsAcyclic.exists_involution {D : SimpleGraph X} (h : D.IsAcyclic)
    {g : X → X} (hi : Injective g) (hg : ∀ x, D.Adj x (g x)) :
    ∃ m : X → X, Involutive m ∧ ∀ x, g x = m x ∨ g (m x) = x := by
  let c := h.coloringTwo
  apply exists_involution_of_switch {x | c x = 0} hi
  intro x
  change c (g x) = 0 ↔ c x ≠ 0
  have := c.valid (hg x)
  omega

/-- Reversing an arrow cannot give another selected arrow, even with a new label. -/
private theorem no_reverse {ι : Type*} {f : X → X} {u : ι × X → X}
    (h : ∀ p, u p ∉ periodicPts f ∧ f (u p) = p.2) {i j : ι} {x y : X}
    (hxy : u (i, x) = y) (hyx : u (j, y) = x) : False := by
  have ha := h (i, x)
  have hb := h (j, y)
  rw [hxy] at ha
  rw [hyx] at hb
  apply ha.1
  apply mk_mem_periodicPts (by decide : 0 < 2)
  change f (f y) = y
  rw [ha.2]
  exact hb.2

/-- The same two-colouring works for all labels. No two matchings share an edge. -/
theorem exists_parent_matchings {ι : Type*} (f : X → X) {u : ι × X → X}
    (hi : Injective u) (h : ∀ p, u p ∉ periodicPts f ∧ f (u p) = p.2) :
    ∃ m : ι → X → X, (∀ i, Involutive (m i)) ∧ (∀ x, Injective (fun i ↦ m i x)) ∧
      ∀ i x, (parentForest f).Adj x (m i x) := by
  have aux (i : ι) : ∃ m : X → X, Involutive m ∧
      ∀ x, u (i, x) = m x ∨ u (i, m x) = x :=
    (isAcyclic_parentForest f).exists_involution (g := fun x ↦ u (i, x))
      (fun _ _ he ↦ congrArg Prod.snd (hi he)) (fun x ↦ Or.inr (h (i, x)))
  choose m hm he using aux
  refine ⟨m, hm, fun x i j hij ↦ ?_, fun i x ↦ ?_⟩
  · change m i x = m j x at hij
    have hj := he j x
    rw [← hij] at hj
    rcases he i x with a | a <;> rcases hj with b | b
    · exact congrArg Prod.fst (hi (a.trans b.symm))
    · exact (no_reverse h a b).elim
    · exact (no_reverse h b a).elim
    · exact congrArg Prod.fst (hi (a.trans b.symm))
  · rcases he i x with a | a
    · rw [← a]
      exact Or.inr (h (i, x))
    · have ha := h (i, m i x)
      rw [a] at ha
      exact Or.inl ha

end SimpleGraph
