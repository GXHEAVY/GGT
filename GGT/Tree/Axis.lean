/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Automorphism
public import GGT.Tree.Hyperbolicity

/-!
# The axis of a translation

**Source.** De la Harpe and Préaux,
[page 10](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10).
The axis is precisely the set of minimum displacement. We compute displacement
by projecting onto the axis and using the four-point inequality.
-/

public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {g : D ≃g D} {l : ℤ → V} {m : ℕ}

theorem InvertsEdge.no_fixed (h : InvertsEdge g) (t : D.IsTree) (v : V) : g v ≠ v := by
  obtain ⟨x, ha, he⟩ := h
  intro hv
  have := g.dist_eq v (g x)
  rw [hv, he] at this
  exact t.dist_ne_of_adj v ha this

namespace TranslatesLine

variable (h : TranslatesLine g l m)
include h

theorem dist_apply (i : ℤ) : D.dist (l i) (g (l i)) = m := by
  rw [h.2.2, h.1 i m]

/-- The displacement at a vertex is the step plus twice its distance to the axis. -/
theorem displacement (t : D.IsTree) (x : V) :
    ∃ a ∈ Set.range l, (∀ v ∈ Set.range l, D.dist x a ≤ D.dist x v) ∧
      D.dist x (g x) = m + 2 * D.dist x a := by
  have hc := h.1.convex t
  obtain ⟨a, ⟨ha, hmin⟩, _⟩ := t.existsUnique_nearest (Set.range_nonempty l) hc x
  refine ⟨a, ha, hmin, ?_⟩
  obtain ⟨i, rfl⟩ := ha
  have hb : g (l i) ∈ Set.range l := ⟨_, (h.2.2 i).symm⟩
  have hg : ∀ v ∈ Set.range l, D.dist (g x) (g (l i)) ≤ D.dist (g x) v := by
    rintro _ ⟨j, rfl⟩
    have hs := h.2.2 (j - m)
    rw [sub_add_cancel] at hs
    rw [← hs, g.dist_eq, g.dist_eq]
    exact hmin _ (Set.mem_range_self _)
  have ha := Set.mem_range_self (f := l) i
  have e₁ := t.connected.mem_vertexInterval.mp (t.mem_interval_of_nearest hc ha hmin _ hb)
  have e₂ := t.connected.mem_vertexInterval.mp (t.mem_interval_of_nearest hc hb hg _ ha)
  have e₃ := t.four_point x (g x) (g (l i)) (l i)
  have e₄ := t.connected.dist_triangle (u := x) (v := g (l i)) (w := g x)
  rw [dist_comm (u := g (l i)) (v := l i)] at e₂ e₃
  rw [dist_comm (u := g (l i)) (v := g x)] at e₄
  have := g.dist_eq x (l i)
  have := h.dist_apply i
  have := h.2.1
  omega

theorem le_displacement (t : D.IsTree) (x : V) : m ≤ D.dist x (g x) := by
  obtain ⟨_, _, _, h⟩ := h.displacement t x
  omega

theorem mem_range_iff (t : D.IsTree) (x : V) :
    x ∈ Set.range l ↔ D.dist x (g x) = m := by
  constructor
  · rintro ⟨i, rfl⟩
    exact h.dist_apply i
  · intro he
    obtain ⟨a, ha, _, h⟩ := h.displacement t x
    rwa [t.connected.dist_eq_zero_iff.mp (show D.dist x a = 0 by omega)]

/-- An axis is unique as a set. Its parametrisation may choose a different origin. -/
theorem unique (t : D.IsTree) {r : ℤ → V} {n : ℕ} (k : TranslatesLine g r n) :
    m = n ∧ Set.range l = Set.range r := by
  have e := (h.le_displacement t (r 0)).trans_eq (k.dist_apply 0)
  have f := (k.le_displacement t (l 0)).trans_eq (h.dist_apply 0)
  obtain rfl := le_antisymm e f
  exact ⟨rfl, Set.ext fun x ↦ (h.mem_range_iff t x).trans (k.mem_range_iff t x).symm⟩

theorem no_fixed (t : D.IsTree) (x : V) : g x ≠ x := by
  intro he
  have := h.le_displacement t x
  rw [he, dist_self] at this
  exact h.2.1.not_ge this

theorem not_invertsEdge (t : D.IsTree) : ¬ InvertsEdge g := by
  rintro ⟨x, ha, he⟩
  obtain ⟨a, ha', _, hd⟩ := h.displacement t x
  rw [dist_eq_one_iff_adj.mpr ha] at hd
  have := h.2.1
  obtain rfl := t.connected.dist_eq_zero_iff.mp (show D.dist x a = 0 by omega)
  obtain ⟨i, rfl⟩ := ha'
  rw [h.2.2, h.2.2] at he
  have := h.1.injective he
  omega

end TranslatesLine
end SimpleGraph
