/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallBall

/-!
# Which ball directions contain geodesic rays?

**Source.** Genevois, [Appendix A, pp. 53–55](https://arxiv.org/pdf/1610.07791#page=53),
constructs rays for individual Roller choices under a countability assumption.
We only seek a ray in the same components outside balls. This requires no
enumeration of the walls.
-/

@[expose] public section

open Set Filter
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}

/-- A unit-speed ray starting at the basepoint stays eventually in each part. -/
def BallEnd.Visible (a : D.BallEnd o) : Prop :=
  ∃ r : ℕ → V, r 0 = o ∧ (∀ n, D.Adj (r n) (r (n + 1))) ∧
    (∀ n, D.dist o (r n) = n) ∧ ∀ n, ∀ᶠ m in atTop, r m ∈ (a.part n).supp

namespace WallDual.Boundary

private def Ahead (D : SimpleGraph V) (b : Boundary W) (o x : V) : Prop :=
  ∃ F, ∀ y ∈ b.sector F, x ∈ D.vertexInterval o y

private theorem next_step (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (b : Boundary W) (o x : V) (hx : Ahead D b o x) :
    ∃ w, Ahead D b o w ∧ D.Adj x w ∧ D.dist o w = D.dist o x + 1 := by
  classical
  obtain ⟨F, hf⟩ := hx
  obtain ⟨G, hg⟩ := b.sector_avoids {x}
  have ne : x ∉ b.sector (F ∪ G) := fun hx ↦
    hg x (fun i hi ↦ hx i (Finset.mem_union_right _ hi)) (Finset.mem_singleton_self _)
  have c := g.connected
  obtain ⟨z, hz, _⟩ := g.existsUnique_gate (b.sector_nonempty h g (F ∪ G))
    (b.sector_convex h c (F ∪ G)) x
  have hn : x ≠ z := fun he ↦ ne (he.symm ▸ hz.1)
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x z
  obtain ⟨w, hw, hd⟩ : ∃ w, D.Adj x w ∧ D.dist x w + D.dist w z = D.dist x z := by
    cases p with
    | nil => contradiction
    | @cons _ w _ ha p =>
      exact ⟨w, ha, c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp (by simp))⟩
  have hs (y : V) (hy : y ∈ b.sector (F ∪ G)) :
      w ∈ D.vertexInterval o y ∧ D.dist o w = D.dist o x + 1 := by
    have ht := c.mem_vertexInterval.mp (hf y (fun i hi ↦ hy i (Finset.mem_union_left _ hi)))
    have hu := hz.dist_add c hy
    have hv := c.dist_triangle (u := o) (v := x) (w := w)
    have ha := c.dist_triangle (u := w) (v := z) (w := y)
    have hb := c.dist_triangle (u := o) (v := w) (w := y)
    have := dist_eq_one_iff_adj.mpr hw
    rw [c.mem_vertexInterval]
    constructor <;> omega
  exact ⟨w, ⟨F ∪ G, fun y hy ↦ (hs y hy).1⟩, hw, (hs z hz.1).2⟩

theorem visible (h : D.IsWallMap W) (g : D.IsMedianGraph) (b : Boundary W) (o : V) :
    (b.toBallEnd h g o).Visible := by
  classical
  let T := {x // Ahead D b o x}
  let start : T := ⟨o, ∅, fun y _ ↦ by rw [g.connected.mem_vertexInterval]; simp⟩
  have ht (x : T) : ∃ y : T, D.Adj x.val y.val ∧ D.dist o y.val = D.dist o x.val + 1 := by
    obtain ⟨w, hw, ha, he⟩ := next_step h g b o _ x.property
    exact ⟨⟨w, hw⟩, ha, he⟩
  choose f hf using ht
  let r (n : ℕ) := f^[n] start
  have step (n : ℕ) : r (n + 1) = f (r n) := Function.iterate_succ_apply' _ _ _
  have hd (n : ℕ) : D.dist o (r n).val = n := by
    induction n with
    | zero => exact dist_self
    | succ n ih => rw [step, (hf (r n)).2, ih]
  refine ⟨fun n ↦ (r n).val, rfl, fun n ↦ ?_, hd, fun n ↦ ?_⟩
  · change D.Adj (r n).val (r (n + 1)).val
    rw [step]
    exact (hf (r n)).1
  · obtain ⟨F, hf⟩ := b.tendsToBall h g o n
    filter_upwards [eventually_gt_atTop n] with m hm
    obtain ⟨G, hg⟩ := (r m).property
    obtain ⟨y, hy, hy'⟩ := b.sectors_meet h g F G
    have c := g.connected
    by_contra hn
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist (r m).val y
    obtain ⟨z, hz, hk⟩ := p.meets_cut hn (hf hy)
    have h₁ := c.mem_vertexInterval.mp (hg y hy')
    have h₂ := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp hz)
    have h₃ := c.dist_triangle (u := o) (v := z) (w := y)
    change D.dist z o ≤ n at hk
    rw [dist_comm] at hk
    have := hd m
    omega

theorem exists_iff_visible (h : D.IsWallMap W) (g : D.IsMedianGraph) (a : D.BallEnd o) :
    (∃ b : Boundary W, b.toBallEnd h g o = a) ↔ a.Visible := by
  classical
  refine ⟨fun ⟨b, he⟩ ↦ he ▸ visible h g b o, ?_⟩
  rintro ⟨r, _, ha, hd, ht⟩
  have c := g.connected
  have between (m n : ℕ) (hm : m ≤ n) : r m ∈ D.vertexInterval o (r n) := by
    rw [c.mem_vertexInterval]
    induction hm with
    | refl => simp
    | @step n _ ih =>
      change D.dist o (r m) + D.dist (r m) (r (n + 1)) = D.dist o (r (n + 1))
      have h₁ := c.dist_triangle (u := r m) (v := r n) (w := r (n + 1))
      have h₂ := c.dist_triangle (u := o) (v := r m) (w := r (n + 1))
      have h₃ := dist_eq_one_iff_adj.mpr (ha n)
      have h₄ := hd n
      have h₅ := hd (n + 1)
      omega
  have stable (i : ι) : ∃ t : Prop, ∀ᶠ n in atTop, (i ∈ W (r n) ↔ t) := by
    by_cases h₀ : ∀ m, i ∈ W (r m) ↔ i ∈ W o
    · exact ⟨_, Eventually.of_forall h₀⟩
    push Not at h₀
    obtain ⟨m, hm⟩ := h₀
    refine ⟨i ∈ W (r m), ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have hu : i ∈ W o ∆ W (r m) := by rw [mem_symmDiff]; tauto
    have hv := Set.disjoint_left.mp
      ((h.mem_vertexInterval_iff c).mp (between m n hn)) hu
    rw [mem_symmDiff] at hv
    tauto
  choose P hP using stable
  let s := {i | P i}
  have hc : Consistent W s := by
    intro i j
    obtain ⟨n, hi, hj⟩ := ((hP i).and (hP j)).exists
    exact ⟨r n, hi, hj⟩
  have hn : s ∉ range W := by
    rintro ⟨x, hx⟩
    let m := D.dist o x + 1
    have hi : r m ∈ D.vertexInterval o x := by
      apply (h.mem_vertexInterval_iff c).mpr
      apply Set.disjoint_left.mpr
      intro i hi hj
      obtain ⟨n, he, hmn⟩ := ((hP i).and (eventually_ge_atTop m)).exists
      have hs : i ∈ W (r n) ↔ i ∈ W x := by rw [hx]; exact he
      apply Set.disjoint_left.mp ((h.mem_vertexInterval_iff c).mp (between m n hmn)) hi
      rwa [mem_symmDiff, hs, ← mem_symmDiff]
    have h₁ := c.mem_vertexInterval.mp hi
    rw [hd] at h₁
    unfold m at h₁
    omega
  let b : Boundary W := ⟨s, hc, hn⟩
  refine ⟨b, ?_⟩
  apply BallEnd.ext
  funext k
  obtain ⟨F, hf⟩ := b.tendsToBall h g o k
  have he : ∀ᶠ n in atTop, ∀ i ∈ F, (i ∈ W (r n) ↔ P i) :=
    (eventually_all_finset F).mpr fun i _ ↦ hP i
  obtain ⟨n, hx, hy⟩ := (he.and (ht k)).exists
  exact (hf hx).choose_spec.symm.trans hy.choose_spec

end WallDual.Boundary
end SimpleGraph
