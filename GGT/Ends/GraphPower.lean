/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Shortcuts
import Mathlib.Data.Nat.Find

/-!
# Full graph powers preserve geodesic visibility

**Source.** Seward, [proof of Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
uses the graph of all positive distances at most a fixed bound. We show
that geodesic rays in this graph eventually make full progress in the original graph.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {R : ℕ} {a : D.BallEnd o}

theorem Connected.stepGraph_dist_le_iff (c : D.Connected) (hR : 0 < R)
    (x y : V) (n : ℕ) : (D.stepGraph R).dist x y ≤ n ↔ D.dist x y ≤ R * n := by
  refine ⟨fun h ↦ (c.stepGraph_bounds hR x y).2.trans (Nat.mul_le_mul_left _ h), ?_⟩
  have t := c.mono (D.le_stepGraph hR)
  induction n generalizing x with
  | zero => simp [c.dist_eq_zero_iff, t.dist_eq_zero_iff]
  | succ n ih =>
    rw [Nat.mul_succ]
    intro h
    by_cases hx : D.dist x y ≤ R
    · by_cases he : x = y
      · simp [he]
      exact (dist_eq_one_iff_adj.mpr
        (show (D.stepGraph R).Adj x y from ⟨he, c _ _, hx⟩)).trans_le (Nat.succ_pos _)
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x y
    have hu := c.dist_getVert_of_shortest hp (lt_of_not_ge hx).le
    have he := c.mem_vertexInterval.mp
      (c.mem_vertexInterval_of_shortest hp (p.getVert_mem_support R))
    have ne : p.getVert R ≠ x := by
      intro he
      rw [he, dist_self] at hu
      omega
    exact (t.dist_le_succ_iff _ _ _).mpr (.inr
      ⟨p.getVert R, ih _ (by omega), ne, c _ _, dist_comm.trans_le hu.le⟩)

/-- Matching a tail of a sequence in the interval order suffices.
The sequence need not start at the basepoint or have unit steps. -/
theorem BallEnd.visible_of_intervals (c : D.Connected) {r : ℕ → V}
    (he : ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp)
    (hi : ∀ᶠ i in atTop, ∀ᶠ j in atTop, r i ∈ D.vertexInterval o (r j)) :
    a.Visible := by
  classical
  let T := {x // ∀ᶠ j in atTop, x ∈ D.vertexInterval o (r j)}
  let start : T := ⟨o, Eventually.of_forall fun i ↦ by rw [c.mem_vertexInterval]; simp⟩
  have ht (x : T) : ∃ y : T, D.Adj x.val y.val ∧ D.dist o y.val = D.dist o x.val + 1 := by
    obtain ⟨i, hx, hu, hv⟩ := (x.property.and (hi.and (he (D.dist o x.val)))).exists
    have hn : x.val ≠ r i := by
      have hd := a.far _ hv
      rw [dist_comm] at hd
      exact fun h ↦ hd.ne (by rw [h])
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x.val (r i)
    obtain ⟨w, hw, hd⟩ : ∃ w, D.Adj x.val w ∧ D.dist x.val w + D.dist w (r i) =
        D.dist x.val (r i) := by
      have hh : 1 ≤ D.dist x.val (r i) := Nat.pos_of_ne_zero (mt c.dist_eq_zero_iff.mp hn)
      exact ⟨p.getVert 1, dist_eq_one_iff_adj.mp (c.dist_getVert_of_shortest hp hh),
        c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp (p.getVert_mem_support _))⟩
    have hw' : D.dist o w = D.dist o x.val + 1 ∧ w ∈ D.vertexInterval o (r i) := by
      have h₁ := c.dist_triangle (u := o) (v := x.val) (w := w)
      have h₂ := c.dist_triangle (u := o) (v := w) (w := r i)
      have := dist_eq_one_iff_adj.mpr hw
      rw [c.mem_vertexInterval] at hx ⊢
      constructor <;> omega
    refine ⟨⟨w, hu.mono fun j hj ↦ ?_⟩, hw, hw'.1⟩
    have h₁ := c.dist_triangle (u := w) (v := r i) (w := r j)
    have h₂ := c.dist_triangle (u := o) (v := w) (w := r j)
    have h₃ := c.mem_vertexInterval.mp hw'.2
    rw [c.mem_vertexInterval] at hj ⊢
    omega
  choose f hf using ht
  let s (n : ℕ) := f^[n] start
  have step (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' _ _ _
  have hd (n : ℕ) : D.dist o (s n).val = n := by
    induction n with
    | zero => exact dist_self
    | succ n ih => rw [step, (hf (s n)).2, ih]
  refine ⟨fun n ↦ (s n).val, rfl, fun n ↦ ?_, hd, fun n ↦ ?_⟩
  · change D.Adj (s n).val (s (n + 1)).val
    rw [step]
    exact (hf (s n)).1
  · filter_upwards [eventually_gt_atTop n] with m hm
    obtain ⟨i, hi, hx⟩ := ((s m).property.and (he n)).exists
    by_contra hn
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist (s m).val (r i)
    obtain ⟨z, hz, hk⟩ := p.meets_cut hn hx
    have h₁ := c.mem_vertexInterval.mp hi
    have h₂ := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp hz)
    have h₃ := c.dist_triangle (u := o) (v := z) (w := r i)
    change D.dist z o ≤ n at hk
    rw [dist_comm] at hk
    have := hd m
    omega

theorem MapsBallEnd.visible_stepGraph_iff {b : (D.stepGraph R).BallEnd o}
    (hm : MapsBallEnd id a b) (c : D.Connected) (hR : 0 < R) : a.Visible ↔ b.Visible := by
  classical
  have t := c.mono (D.le_stepGraph hR)
  constructor
  · rintro ⟨r, hr, ha, hd, he⟩
    have hu (i j : ℕ) (hij : i ≤ j) : D.dist (r i) (r j) ≤ j - i := by
      induction j, hij using Nat.le_induction with
      | base => simp
      | succ j hij ih =>
        have ht := c.dist_triangle (u := r i) (v := r j) (w := r (j + 1))
        rw [dist_eq_one_iff_adj.mpr (ha j)] at ht
        omega
    refine ⟨fun n ↦ r (R * n), by simpa, fun n ↦ ?_, fun n ↦ ?_, fun k ↦ ?_⟩
    · dsimp only
      rw [Nat.mul_succ]
      refine ⟨fun h ↦ ?_, c _ _, (hu _ _ (Nat.le_add_right _ _)).trans (by omega)⟩
      have hh := congrArg (D.dist o) h
      rw [hd, hd] at hh
      omega
    · exact le_antisymm ((c.stepGraph_dist_le_iff hR _ _ _).mpr (hd _).le)
        (Nat.le_of_mul_le_mul_left ((hd _).symm.le.trans (c.stepGraph_bounds hR _ _).2) hR)
    · obtain ⟨m, h⟩ := hm k
      obtain ⟨i, hi⟩ := eventually_atTop.1 (he m)
      filter_upwards [eventually_ge_atTop i] with j hj
      exact h (hi _ (hj.trans (Nat.le_mul_of_pos_left j hR)))
  · rintro ⟨r, _, ha, hd, he⟩
    have hg := hm.reverse_between c (D.le_stepGraph hR) le_rfl
    have hu (i j : ℕ) (hij : i ≤ j) :
        D.dist (r i) (r j) + R * i ≤ R * j := by
      induction j, hij using Nat.le_induction with
      | base => simp
      | succ j hij ih =>
        have ht := c.dist_triangle (u := r i) (v := r j) (w := r (j + 1))
        have hx : D.dist (r j) (r (j + 1)) ≤ R := (ha j).2.2
        rw [Nat.mul_succ]
        omega
    let δ (i : ℕ) := R * i - D.dist o (r i)
    have hδ (i : ℕ) : δ i ≤ R := by
      unfold δ
      cases i with
      | zero => simp
      | succ i =>
        have hn : ¬ D.dist o (r (i + 1)) ≤ R * i := by
          rw [← c.stepGraph_dist_le_iff hR, hd]
          omega
        rw [Nat.mul_succ]
        omega
    let P (d : ℕ) := ∃ i, δ i = d
    obtain ⟨k, hk⟩ := Nat.findGreatest_spec (P := P) (hδ 0) (show P (δ 0) from ⟨0, rfl⟩)
    have hmax (j : ℕ) : δ j ≤ δ k := hk.symm ▸
      Nat.le_findGreatest (P := P) (hδ j) (show P (δ j) from ⟨j, rfl⟩)
    refine BallEnd.visible_of_intervals (r := r) c (fun m ↦ ?_) ?_
    · obtain ⟨n, h⟩ := hg m
      exact (he n).mono fun _ hx ↦ h hx
    filter_upwards [eventually_ge_atTop k] with i hi
    filter_upwards [eventually_ge_atTop i] with j hj
    have ht := c.dist_triangle (u := o) (v := r k) (w := r i)
    have hv := c.dist_triangle (u := o) (v := r i) (w := r j)
    have h₁ := hu k i hi
    have h₂ := hu i j hj
    have h₃ := hmax j
    have hk' := (c.stepGraph_bounds hR o (r k)).2
    rw [hd] at hk'
    unfold δ at h₃
    rw [c.mem_vertexInterval]
    omega

end SimpleGraph
