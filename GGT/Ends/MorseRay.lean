/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductRay
public import GGT.Ends.QuasiVisible
public import GGT.Metric.Morse

/-!
# Geodesic visibility from stability of quasi-geodesics

**Sources.** Gouëzel,
[The Morse–Gromov theorem](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=68),
for stability. Compare [Beyrer and Fioravanti, Proposition 2.8](https://arxiv.org/pdf/1810.08087#page=16),
for combinatorial representatives of CAT(0) rays in finite-dimensional cubulations.
We work directly with graph intervals and require no local finiteness.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}
    {o : V} {p : W} {a : D.BallEnd o} {b : E.BallEnd p} {A C : ℕ}

/-- Uniform control on finite prefixes forces pairwise products to diverge
in a graph with thin triangles. The basepoint may be arbitrary. -/
theorem Connected.gromovSequence_of_prefixes (c : D.Connected) (h : D.HasThinTriangles C)
    (o : V) {r : ℕ → V} (hr : ∀ n, D.IsQuasiGeodesic A n r) : D.IsGromovSequence o r := by
  obtain ⟨M, hM⟩ := c.morse h A
  intro k
  let L := D.dist (r 0) o
  let N := A * (k + L + M + 1) + 1
  have aux (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      2 * k + D.dist (r i) (r j) < D.dist o (r i) + D.dist o (r j) := by
    have hl : k + L + M < D.dist (r 0) (r i) := by
      by_contra! hn
      have hx := (hr i).time i 0 le_rfl (Nat.zero_le _)
      rw [dist_comm] at hx
      have := Nat.mul_le_mul_left A (Nat.add_le_add_right hn 1)
      unfold N at hi
      omega
    obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist (r 0) (r j)
    obtain ⟨z, hz, he⟩ := (hM (hr j) w hw).2 i hij
    have ht := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hw hz)
    have h₁ := c.dist_triangle (u := r 0) (v := z) (w := r i)
    rw [dist_comm (u := z) (v := r i)] at h₁
    have h₂ := c.dist_triangle (u := r i) (v := z) (w := r j)
    have h₃ := c.dist_triangle (u := r 0) (v := o) (w := r i)
    have h₄ := c.dist_triangle (u := r 0) (v := o) (w := r j)
    unfold L at hl
    omega
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  rcases le_total i j with hij | hji
  · exact aux i j hi hij
  rw [dist_comm, Nat.add_comm (D.dist o (r i))]
  exact aux j i hj hji

theorem BallEnd.visible_iff_quasiVisible (c : D.Connected) (h : D.HasThinTriangles C)
    (med : ∀ x y z, ∃ m, D.IsMedianVertex x y z m)
    (fin : ∀ x y, (D.vertexInterval x y).Finite) : a.Visible ↔ a.QuasiVisible := by
  refine ⟨fun hv ↦ hv.quasiVisible c, ?_⟩
  rintro ⟨r, B, _, hd, he⟩
  have hr (n : ℕ) : D.IsQuasiGeodesic (B + B) n r := by
    constructor
    · intro i _
      simpa using (hd i (i + 1) (Nat.le_succ _)).1
    intro i j _ _
    by_cases hij : i ≤ j
    · exact Nat.le_add_right_of_le hij
    have hi := (hd j i (by omega)).2
    rw [dist_comm] at hi
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  exact (c.gromovSequence_of_prefixes h o hr).visible c med fin he

theorem IsMedianGraph.visible_iff_quasiVisible (g : D.IsMedianGraph)
    (h : D.HasThinTriangles C) : a.Visible ↔ a.QuasiVisible :=
  BallEnd.visible_iff_quasiVisible g.connected h (fun x y z ↦ (g.median x y z).exists)
    g.finite_vertexInterval

theorem MapsBallEnd.visible_iff_of_quasiIsometry {f : V → W} {K : ℕ}
    (hm : MapsBallEnd f a b) (g : D.IsMedianGraph) (t : E.IsMedianGraph)
    (h : D.HasThinTriangles C) (k : E.HasThinTriangles K)
    (hf : let := g.connected.vertexMetric; let := t.connected.vertexMetric;
      Metric.QuasiIsometry f) :
    a.Visible ↔ b.Visible := by
  rw [g.visible_iff_quasiVisible h, t.visible_iff_quasiVisible k]
  exact hm.quasiVisible_iff g.connected t.connected hf

end SimpleGraph
