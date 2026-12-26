/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LineAutomorphisms
import GGT.Tree.StableLength

/-!
# Speeds on trees

**Source.** De la Harpe and Préaux,
[page 10](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10)
describe the axis of a tree automorphism. Here the rank-one lattice acts
by even shifts, so coordinate three translates six steps.
-/

open SimpleGraph PeriodicLine Multiplicative

example (x : ℤ) :
    let g : IntLattice.Lattice 1 := ofAdd (fun _ ↦ 3)
    invariant.stableLength connected g x = 6 := by
  intro g
  have h : TranslatesLine (invariant.aut g) id 6 := by
    refine ⟨geodesic, by decide, fun i ↦ ?_⟩
    change 2 * 3 + i = i + (6 : ℕ)
    omega
  simpa using h.stableLength_eq connected x

variable {V G : Type*} {D : SimpleGraph V} [Group G] [MulAction G V]
  (t : D.IsTree) (ha : D.InvariantUnder G) (g : G) (x : V)

example (h : InvertsEdge (ha.aut g)) :
    ha.stableLength t.connected g x = 0 ∧ g • x ≠ x :=
  ⟨(t.stableLength_eq_zero_iff ha g x).mpr (.inr h), h.no_fixed t x⟩

example (h : InvertsEdge (ha.aut g)) :
    let := t.connected.vertexMetric
    ¬ Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ g ^ n • x) := by
  intro _ he
  obtain ⟨l, m, hl⟩ := (t.quasiIsometricEmbedding_iff_translates ha g x).mp he
  exact hl.not_invertsEdge t h
