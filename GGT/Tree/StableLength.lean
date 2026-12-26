/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.StableLength
public import GGT.Metric.Graph
public import GGT.Tree.Action

/-!
# Stable lengths on trees

**Source.** De la Harpe and Préaux,
[page 10](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10)
describe tree automorphisms and the minimum displacement of a translation.
We relate the classification to stable length in the vertex metric.
-/

@[expose] public section

namespace SimpleGraph

variable {V G : Type*} {D : SimpleGraph V} [Group G] [MulAction G V]

/-- The group acts by isometries in the real vertex metric. -/
theorem InvariantUnder.isIsometricSMul (ha : D.InvariantUnder G) (c : D.Connected) :
    let := c.vertexMetric
    IsIsometricSMul G V := by
  let := c.vertexMetric
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  exact congrArg (Nat.cast : ℕ → ℝ) ((ha.aut g).dist_eq x y)

/-- Stable translation length in the vertex metric of a connected graph. -/
noncomputable abbrev InvariantUnder.stableLength (ha : D.InvariantUnder G)
    (c : D.Connected) (g : G) (x : V) : ℝ :=
  let := c.vertexMetric
  let := ha.isIsometricSMul c
  MulAction.stableLength g x

/-- A translation along any geodesic line has stable length equal to its step. -/
theorem TranslatesLine.stableLength_eq {ha : D.InvariantUnder G} {g : G}
    {l : ℤ → V} {m : ℕ} (h : TranslatesLine (ha.aut g) l m) (c : D.Connected) (x : V) :
    ha.stableLength c g x = m := by
  let := c.vertexMetric
  let := ha.isIsometricSMul c
  rw [InvariantUnder.stableLength, MulAction.stableLength_eq g x (l 0)]
  apply MulAction.stableLength_eq_of_dist_pow_smul
  intro n
  rw [h.pow_smul]
  change (D.dist (l 0) (l (0 + n * (m : ℤ))) : ℝ) = _
  simpa using congrArg (Nat.cast : ℕ → ℝ) (h.1 0 (n * m))

/-- An edge inversion has zero stable length even though it moves both endpoints. -/
theorem InvertsEdge.stableLength_eq_zero {ha : D.InvariantUnder G} {g : G}
    (h : InvertsEdge (ha.aut g)) (c : D.Connected) (x : V) :
    ha.stableLength c g x = 0 := by
  let := c.vertexMetric
  let := ha.isIsometricSMul c
  obtain ⟨v, _, h⟩ := h
  have he : g ^ 2 • v = v := by rw [sq, mul_smul]; exact h
  have hz := MulAction.stableLength_eq_zero_of_fixed _ _ he
  rw [MulAction.stableLength_pow, MulAction.stableLength_eq g v x] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The stable length vanishes precisely for vertex fixers and edge inversions. -/
theorem IsTree.stableLength_eq_zero_iff (t : D.IsTree) (ha : D.InvariantUnder G) (g : G)
    (x : V) :
    ha.stableLength t.connected g x = 0 ↔ (∃ v : V, g • v = v) ∨ InvertsEdge (ha.aut g) := by
  constructor
  · intro hz
    rcases t.automorphism_cases (ha.aut g) with hf | hi | ⟨l, m, ht, _⟩
    · exact Or.inl hf
    · exact Or.inr hi
    · rw [ht.stableLength_eq] at hz
      exact (ht.2.1.ne' (Nat.cast_eq_zero.mp hz)).elim
  · rintro (⟨v, hv⟩ | hi)
    · let := t.connected.vertexMetric
      let := ha.isIsometricSMul t.connected
      rw [InvariantUnder.stableLength, MulAction.stableLength_eq g x v]
      exact MulAction.stableLength_eq_zero_of_fixed g v hv
    · exact hi.stableLength_eq_zero t.connected x

/-- Positive speed on a tree detects translations, without ruling out edge inversions. -/
theorem IsTree.stableLength_pos_iff (t : D.IsTree) (ha : D.InvariantUnder G) (g : G)
    (x : V) :
    0 < ha.stableLength t.connected g x ↔ ∃ l m, TranslatesLine (ha.aut g) l m := by
  constructor
  · intro hp
    have hn := mt (t.stableLength_eq_zero_iff ha g x).mpr hp.ne'
    exact (t.translates_iff_no_fixed (not_or.mp hn).2).mpr (not_or.mp hn).1
  · rintro ⟨l, m, h⟩
    rw [h.stableLength_eq]
    exact Nat.cast_pos.mpr h.2.1

/-- Stable lengths of tree automorphisms are nonnegative integers. -/
theorem IsTree.exists_nat_stableLength (t : D.IsTree) (ha : D.InvariantUnder G) (g : G)
    (x : V) : ∃ m : ℕ, ha.stableLength t.connected g x = m := by
  rcases t.automorphism_cases (ha.aut g) with hf | hi | ⟨l, m, ht, _⟩
  · exact ⟨0, by rw [Nat.cast_zero]; exact (t.stableLength_eq_zero_iff ha g x).mpr (.inl hf)⟩
  · exact ⟨0, by rw [Nat.cast_zero]; exact hi.stableLength_eq_zero t.connected x⟩
  · exact ⟨m, ht.stableLength_eq t.connected x⟩

/-- A cyclic orbit in a tree is quasi-isometrically embedded exactly for a translation. -/
theorem IsTree.quasiIsometricEmbedding_iff_translates (t : D.IsTree) (ha : D.InvariantUnder G)
    (g : G) (x : V) :
    let := t.connected.vertexMetric
    Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ g ^ n • x) ↔
      ∃ l m, TranslatesLine (ha.aut g) l m := by
  let := t.connected.vertexMetric
  let := ha.isIsometricSMul t.connected
  exact (MulAction.stableLength_pos_iff g x).symm.trans (t.stableLength_pos_iff ha g x)

end SimpleGraph
