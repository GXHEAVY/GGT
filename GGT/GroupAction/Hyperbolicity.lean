/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WordHyperbolic
public import GGT.GroupAction.SvarcMilnor
public import GGT.Growth.FiniteIndexMetric

/-!
# Hyperbolicity from a geometric action or a finite-index embedding

**Sources.** Clara Löh, *Geometric Group Theory*,
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111),
[Corollary 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
and [§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174).
-/

public section

open Metric SimpleGraph MulAction

variable {V G H : Type*} [Group G] [Group H] {D : SimpleGraph V}

/-- An action with finite stabilisers and finitely many vertex orbits detects
word hyperbolicity on a connected locally finite graph. -/
theorem SimpleGraph.InvariantUnder.wordHyperbolic_iff [MulAction G V]
    (ha : D.InvariantUnder G) (c : D.Connected) (o : V) [D.LocallyFinite]
    [Finite (orbitRel.Quotient G V)] [Finite (stabilizer G o)] :
    Group.WordHyperbolic G ↔ ∃ C, D.HasThinTriangles C := by
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (ha.fg c o)
  have he := P.mulCayley_connected.bound_iff_of_quasiIsometry c (f := fun g : G ↦ g • o)
  rw [P.mulCayley_vertexMetric] at he
  exact P.wordHyperbolic_iff.trans ((he (ha.svarc_milnor c o P)).trans c.exists_bound_iff_thin)

theorem Group.wordHyperbolic_iff_of_finiteIndex [FG G] [FG H]
    (f : G →* H) (hf : Function.Injective f) [f.range.FiniteIndex] :
    WordHyperbolic G ↔ WordHyperbolic H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (show FG G from inferInstance)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (show FG H from inferInstance)
  exact P.wordHyperbolic_iff_of_quasiIsometry Q (P.isQuasiIsometry_of_finiteIndex Q f hf)

theorem Group.WordHyperbolic.of_finite (G : Type*) [Group G] [Finite G] :
    WordHyperbolic G := by
  obtain ⟨n, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (show FG G from inferInstance)
  let := P.normedGroup
  obtain ⟨R, hr⟩ := (Set.finite_range fun p : G × G ↦ dist p.1 p.2).bddAbove
  refine ⟨n, P, R, fun o x y z ↦ ?_⟩
  have hl : dist o x ≤ R := hr (Set.mem_range_self (o, x))
  exact (sub_nonpos.mpr ((min_le_left _ _).trans
    ((gromovProduct_le_dist_left o x y).trans hl))).trans (gromovProduct_nonneg o x z)
