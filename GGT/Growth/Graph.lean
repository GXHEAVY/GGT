/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SvarcMilnor
public import GGT.Growth.Lattice

/-!
# Growth of graphs with finitely many vertex orbits

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
and [Prop. 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139).
We apply the counting argument to vertices of a graph. The graph ball counts all
vertices in range, even those outside the orbit of its centre.
-/

@[expose] public section

namespace SimpleGraph

open MulAction Set Metric

variable {V G ι : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}

/-- The number of vertices at distance at most `r`. Mathlib's graph balls are open. -/
noncomputable def ballGrowth (D : SimpleGraph V) (o : V) (r : ℕ) :=
  (D.ball o (r + 1)).ncard

namespace Connected

variable (c : D.Connected) [D.LocallyFinite]

include c

theorem finite_ball_succ (o : V) (r : ℕ) : (D.ball o (r + 1)).Finite := by
  rw [← c.vertex_closedBall_eq_ball, c.vertex_closedBall]
  exact c.finite_closedBall o r

theorem ballGrowth_mono (o : V) : Monotone (D.ballGrowth o) :=
  fun _ _ h ↦ ncard_le_ncard (ball_mono (by gcongr)) (c.finite_ball_succ o _)

theorem ballGrowth_pos (o : V) (r : ℕ) : 0 < D.ballGrowth o r :=
  (ncard_pos (c.finite_ball_succ o r)).mpr ⟨o, mem_ball_self (by simp)⟩

end Connected

namespace InvariantUnder

variable (ha : D.InvariantUnder G) (c : D.Connected)
  [D.LocallyFinite] [Finite (orbitRel.Quotient G V)] (o : V) [Finite (stabilizer G o)]

include ha c

/-- An orbit map compares word growth with growth of the entire graph. -/
theorem growthEquiv [Finite ι] (P : Group.Generators G ι) :
    GrowthEquiv P.wordGrowth (D.ballGrowth o) := by
  let := P.normedGroup
  let := c.vertexMetric
  have hf : Metric.QuasiIsometry (fun g : G ↦ g • o) := ha.svarc_milnor c o P
  have fin (x : V) (r : ℕ) : (closedBall x r).Finite := by
    rw [c.vertex_closedBall]
    exact c.finite_closedBall x r
  constructor
  · obtain ⟨C, M, hC, _, h⟩ := hf.1.ncard_closedBall_le P.finite_word_closedBall
      (fun r ↦ ⟨P.wordGrowth r, fun x ↦ (P.ncard_word_closedBall x r).le⟩) fin
    refine GrowthLE.of_bound (c.ballGrowth_mono o) (M := M) (B := C) hC fun r ↦ ?_
    simpa only [P.ncard_word_closedBall, one_smul, c.vertex_closedBall_eq_ball, ballGrowth]
      using h 1 r
  · obtain ⟨u, hu, _⟩ := hf.exists_quasiInverse
    obtain ⟨R, hd⟩ := ha.exists_radius o
    have bound (r : ℕ) : ∃ M : ℕ, ∀ x : V, (closedBall x r).ncard ≤ M := by
      refine ⟨{y | D.dist y o ≤ r + R}.ncard, fun x ↦ ?_⟩
      rw [c.vertex_closedBall]
      exact ha.uniform_ball_bound c o hd r x
    obtain ⟨C, M, hC, _, h⟩ := hu.1.ncard_closedBall_le fin bound P.finite_word_closedBall
    refine GrowthLE.of_bound P.wordGrowth_mono (M := M) (B := C) hC fun r ↦ ?_
    simpa only [P.ncard_word_closedBall, c.vertex_closedBall_eq_ball, ballGrowth] using h o r

/-- The degree of polynomial word growth is the degree of vertex growth. -/
theorem polynomialGrowth_iff [Finite ι] (P : Group.Generators G ι) (d : ℕ) :
    HasPolynomialGrowthOfDegree P.wordGrowth d ↔
      HasPolynomialGrowthOfDegree (D.ballGrowth o) d := by
  have h := ha.growthEquiv c o P
  exact ⟨h.polynomialGrowth P.wordGrowth_mono P.wordGrowth_pos
    (c.ballGrowth_mono o) (c.ballGrowth_pos o),
    h.symm.polynomialGrowth (c.ballGrowth_mono o) (c.ballGrowth_pos o)
      P.wordGrowth_mono P.wordGrowth_pos⟩

end InvariantUnder

/-- A periodic graph with a rank-`d` lattice action has degree-`d` ball growth. -/
theorem polynomialGrowth_of_lattice_action {d : ℕ} [MulAction (IntLattice.Lattice d) V]
    (ha : D.InvariantUnder (IntLattice.Lattice d)) (c : D.Connected)
    [D.LocallyFinite] [Finite (orbitRel.Quotient (IntLattice.Lattice d) V)]
    (o : V) [Finite (stabilizer (IntLattice.Lattice d) o)] :
    HasPolynomialGrowthOfDegree (D.ballGrowth o) d :=
  (ha.polynomialGrowth_iff c o (IntLattice.cube d) d).mp (IntLattice.cube_polynomialGrowth d)

end SimpleGraph
