/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductEnd
public import GGT.Ends.Visible
public import GGT.Metric.Semicube
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# From Gromov sequences to rays in modular graphs with finite intervals

**Sources.** Chalopin et al., [p. 23](https://arxiv.org/pdf/1409.3892#page=23),
define modular graphs by existence of medians. Buckley and Falk,
[pp. 3–4](https://archive.maths.nuim.ie/staff/sbuckley/Papers/CAT0_natural.pdf#page=3),
use Gromov sequences to select ends. We extract a geodesic in the same
ball direction by choosing steps in finite intervals.
-/

@[expose] public section

open Filter Set
open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {r : ℕ → V} {a : D.BallEnd o}

/-- The canonical wall coordinates embed every interval in a finite cube. -/
theorem IsMedianGraph.finite_vertexInterval (g : D.IsMedianGraph) (x y : V) :
    (D.vertexInterval x y).Finite := by
  have h := g.isWallMap_edgeSides x
  have hx : D.edgeSides x x = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ h ↦ h.2.1 h.1
  have hy := (h.count (g.connected x y)).1
  simp [hx, Set.symmDiff_def] at hy
  exact (hy.powerset.preimage (h.injective g.connected).injOn).subset fun _ hz ↦
    (h.mem_vertexInterval_of_empty_iff g.connected hx).mp hz

/-- Extend x by one step towards both destinations when their product
is larger than the radius of x. No uniqueness of medians is needed. -/
theorem Connected.common_step (c : D.Connected) (med : ∀ u v w, ∃ m, D.IsMedianVertex u v w m)
    {x y z : V} (hy : x ∈ D.vertexInterval o y) (hz : x ∈ D.vertexInterval o z)
    (hp : 2 * D.dist o x + D.dist y z < D.dist o y + D.dist o z) :
    ∃ w ∈ D.vertexInterval x y, D.Adj x w ∧ D.dist o w = D.dist o x + 1 ∧
      w ∈ D.vertexInterval o z := by
  obtain ⟨m, hm, hu, hv⟩ := med y z x
  have hn : 1 ≤ D.dist x m := by
    rw [c.mem_vertexInterval] at hy hz hm hu hv
    rw [dist_comm (u := y)] at hm
    omega
  obtain ⟨p, h⟩ := c.exists_walk_length_eq_dist x m
  let w := p.getVert 1
  have hw : w ∈ D.vertexInterval x m :=
    c.mem_vertexInterval_of_shortest h (p.getVert_mem_support 1)
  have hd : D.dist x w = 1 := c.dist_getVert_of_shortest h hn
  refine ⟨w, c.mem_vertexInterval_of_mem_left hu hw, dist_eq_one_iff_adj.mp hd, ?_⟩
  have he := c.mem_vertexInterval_of_mem_left hv hw
  rw [c.mem_vertexInterval] at hz he ⊢
  have h₁ := c.dist_triangle (u := o) (v := x) (w := w)
  have h₂ := c.dist_triangle (u := o) (v := w) (w := z)
  constructor <;> omega

theorem IsGromovSequence.extract_ray (h : D.IsGromovSequence o r) (c : D.Connected)
    (med : ∀ x y z, ∃ m, D.IsMedianVertex x y z m)
    (fin : ∀ x y, (D.vertexInterval x y).Finite) :
    ∃ s : ℕ → V, s 0 = o ∧ (∀ n, D.Adj (s n) (s (n + 1))) ∧
      (∀ n, D.dist o (s n) = n) ∧ ∀ k N, ∃ i ≥ N, s k ∈ D.vertexInterval o (r i) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let T := {x // ∀ᶠ j in U.toFilter, x ∈ D.vertexInterval o (r j)}
  let start : T := ⟨o, Eventually.of_forall fun i ↦ by rw [c.mem_vertexInterval]; simp⟩
  have ht (x : T) : ∃ y : T, D.Adj x.val y.val ∧ D.dist o y.val = D.dist o x.val + 1 := by
    obtain ⟨N, hN⟩ := h (D.dist o x.val)
    have late : ∀ᶠ i in U.toFilter, N ≤ i :=
      (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i, hi, hx⟩ := (late.and x.property).exists
    have ha : ∀ᶠ j in U.toFilter, ∃ w ∈ D.vertexInterval x.val (r i),
        D.Adj x.val w ∧ D.dist o w = D.dist o x.val + 1 ∧ w ∈ D.vertexInterval o (r j) := by
      filter_upwards [late, x.property] with j hj hz
      exact c.common_step med hx hz (hN i hi j hj)
    obtain ⟨w, _, hw⟩ := (Ultrafilter.eventually_exists_mem_iff (fin x.val (r i))
      (P := fun w j ↦ D.Adj x.val w ∧ D.dist o w = D.dist o x.val + 1 ∧
        w ∈ D.vertexInterval o (r j))).mp ha
    obtain ⟨_, hw₁, hw₂, _⟩ := hw.exists
    exact ⟨⟨w, hw.mono fun _ hj ↦ hj.2.2⟩, hw₁, hw₂⟩
  choose f hf using ht
  let s (n : ℕ) := f^[n] start
  have step (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' _ _ _
  have hd (n : ℕ) : D.dist o (s n).val = n := by
    induction n with
    | zero => exact dist_self
    | succ n ih => rw [step, (hf (s n)).2, ih]
  refine ⟨fun n ↦ (s n).val, rfl, fun n ↦ ?_, hd, fun k N ↦ ?_⟩
  · change D.Adj (s n).val (s (n + 1)).val
    rw [step]
    exact (hf (s n)).1
  · exact (((eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)).and (s k).property).exists

theorem IsGromovSequence.visible (h : D.IsGromovSequence o r) (c : D.Connected)
    (med : ∀ x y z, ∃ m, D.IsMedianVertex x y z m)
    (fin : ∀ x y, (D.vertexInterval x y).Finite)
    (he : ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp) : a.Visible := by
  obtain ⟨s, h₀, ha, hd, hs⟩ := h.extract_ray c med fin
  refine ⟨s, h₀, ha, hd, fun n ↦ ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he n)
  obtain ⟨i, hi, hx⟩ := hs m N
  apply c.mem_of_product (hN i hi)
  have := c.mem_vertexInterval.mp hx
  rw [hd] at this ⊢
  omega

theorem Connected.dist_on_ray (c : D.Connected)
    (ha : ∀ n, D.Adj (r n) (r (n + 1))) (hd : ∀ n, D.dist o (r n) = n) (i j : ℕ) :
    2 * min i j + D.dist (r i) (r j) = i + j := by
  have hu (m n : ℕ) (hmn : m ≤ n) : D.dist (r m) (r n) ≤ n - m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have ht := c.dist_triangle (u := r m) (v := r n) (w := r (n + 1))
      rw [dist_eq_one_iff_adj.mpr (ha n)] at ht
      omega
  have h₁ := c.dist_triangle (u := o) (v := r i) (w := r j)
  have h₂ := c.dist_triangle (u := o) (v := r j) (w := r i)
  rw [hd, hd] at h₁ h₂
  rw [dist_comm (u := r j)] at h₂
  rcases le_total i j with h | h
  · have := hu i j h
    omega
  · have := hu j i h
    rw [dist_comm (u := r j)] at this
    omega

theorem IsGromovSequence.of_ray (c : D.Connected)
    (ha : ∀ n, D.Adj (r n) (r (n + 1))) (hd : ∀ n, D.dist o (r n) = n) :
    D.IsGromovSequence o r := by
  refine fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩
  rw [hd, hd]
  have := c.dist_on_ray ha hd i j
  omega

theorem BallEnd.visible_iff_gromov (c : D.Connected)
    (med : ∀ x y z, ∃ m, D.IsMedianVertex x y z m)
    (fin : ∀ x y, (D.vertexInterval x y).Finite) :
    a.Visible ↔ ∃ r, D.IsGromovSequence o r ∧ ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp := by
  refine ⟨?_, fun ⟨_, h, he⟩ ↦ h.visible c med fin he⟩
  rintro ⟨s, _, ha, hd, he⟩
  exact ⟨s, IsGromovSequence.of_ray c ha hd, he⟩

end SimpleGraph
