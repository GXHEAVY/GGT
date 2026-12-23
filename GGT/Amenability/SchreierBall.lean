/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Generators
public import GGT.GroupAction.SchreierBall
public import GGT.Growth.Subexponential
public import GGT.Amenability.Counting

/-!
# Subexponential orbit growth and amenability

**Source.** Tim Riley, *What is amenability?* (2009),
[“Amenability and growth”](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8),
gives the argument for word balls. We apply it to
Schreier balls for actions with possibly several orbits.

We work with a left action on a set with counting measure. Subexponential growth at a
single point yields a Følner subsequence of its Schreier balls. Applying Mathlib's
`IsFoelner.amenable` yields an invariant finitely additive probability on all subsets.
For the left regular action this is the classical theorem for groups of subexponential
growth.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Group.Generators

variable {G ι X : Type*} [Group G] [MulAction G X] (P : Generators G ι)

theorem smul_schreierBall_subset_succ (x : X) (i : ι) (r : ℕ) :
    P.val i • P.schreierBall x r ⊆ P.schreierBall x (r + 1) := by
  apply smul_set_subset_iff.mpr
  intro y hy
  exact P.mem_schreierBall_succ.mpr (.inr ⟨y, hy, (i, true), by simp⟩)

variable [Finite ι]

theorem ncard_schreierBall_pos (x : X) (r : ℕ) : 0 < (P.schreierBall x r).ncard :=
  (ncard_pos (P.finite_schreierBall x r)).mpr
    ⟨x, P.mem_schreierBall_iff.mpr ⟨1, by simp, one_smul G x⟩⟩

/-- A generator moves at most twice the size of the next shell in symmetric difference.
The factor two counts arrivals and departures, which have the same cardinality. -/
theorem ncard_smul_schreierBall_symmDiff_le (x : X) (i : ι) (r : ℕ) :
    ((P.val i • P.schreierBall x r) ∆ P.schreierBall x r).ncard ≤
      2 * ((P.schreierBall x (r + 1)).ncard - (P.schreierBall x r).ncard) := by
  let B := P.schreierBall x r
  have hB : B.Finite := P.finite_schreierBall x r
  have heq : (P.val i • B).ncard = B.ncard :=
    ncard_image_of_injective B (MulAction.injective (P.val i))
  have hd := (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hB.smul_set hB).mp heq
  have hle : (P.val i • B \ B).ncard ≤ (P.schreierBall x (r + 1) \ B).ncard :=
    ncard_le_ncard (sdiff_subset_sdiff (P.smul_schreierBall_subset_succ x i r) Subset.rfl)
      (P.finite_schreierBall x _).sdiff
  rw [ncard_sdiff (P.schreierBall_mono x (Nat.le_succ r)) hB] at hle
  rw [symmDiff_def, two_mul]
  apply (ncard_union_le _ _).trans
  exact Nat.add_le_add hle (hd.symm.trans_le hle)

section Discrete

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- A sequence of balls with negligible next shells is Følner for counting measure. -/
theorem isFoelner_schreierBall_of_tendsto (x : X) (r : ℕ → ℕ)
    (h : Tendsto (fun n ↦
      (((P.schreierBall x (r n + 1)).ncard - (P.schreierBall x (r n)).ncard : ℕ) : ℝ) /
        (P.schreierBall x (r n)).ncard) atTop (𝓝 0)) :
    IsFoelner G Measure.count atTop (fun n ↦ P.schreierBall x (r n)) := by
  let := Measure.count_invariant (G := G) (X := X)
  apply P.isFoelner_of_generators
  · exact Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete
  · refine Eventually.of_forall fun n ↦ ?_
    rw [Measure.count_eq_cast (P.finite_schreierBall x _)]
    exact Nat.cast_ne_zero.mpr (P.ncard_schreierBall_pos x _).ne'
  · exact Eventually.of_forall fun n ↦
      (Measure.count_apply_lt_top.mpr (P.finite_schreierBall x _)).ne
  intro i
  have ht := ENNReal.tendsto_ofReal (h.const_mul 2)
  rw [mul_zero, ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_
  intro n
  have hB := P.finite_schreierBall x (r n)
  dsimp only
  rw [Measure.count_eq_cast ((hB.smul_set (a := P.val i)).symmDiff hB),
    Measure.count_eq_cast hB, ← mul_div_assoc,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (P.ncard_schreierBall_pos x _)),
    ENNReal.ofReal_natCast]
  apply ENNReal.div_le_div_right
  rw [← Nat.cast_two (R := ℝ), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  exact Nat.cast_le.mpr (P.ncard_smul_schreierBall_symmDiff_le x i _)

/-- Subexponential growth of one orbit gives a Følner subsequence of its balls. -/
theorem exists_isFoelner_schreierBall (x : X)
    (h : HasSubexponentialGrowth (fun n ↦ (P.schreierBall x n).ncard)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      IsFoelner G Measure.count atTop (fun n ↦ P.schreierBall x (r n)) := by
  obtain ⟨r, hr, ht⟩ := h.exists_strictMono_tendsto_boundary (P.ncard_schreierBall_pos x)
  exact ⟨r, hr, P.isFoelner_schreierBall_of_tendsto x r ht⟩

end Discrete

/-- Subexponential growth at one point suffices for an invariant finitely additive
probability on all subsets of the acted-on set. -/
theorem amenableAction_of_subexponential_growth (x : X)
    (h : HasSubexponentialGrowth (fun n ↦ (P.schreierBall x n).ncard)) :
    ∃ m : Set X → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (g : G) (s : Set X), m (g • s) = m s := by
  let : MeasurableSpace X := ⊤
  let := Measure.count_invariant (G := G) (X := X)
  obtain ⟨r, _, hr⟩ := P.exists_isFoelner_schreierBall x h
  obtain ⟨m, h1, hadd, hinv⟩ := hr.amenable
  exact ⟨m, h1, fun s t ↦ hadd s t MeasurableSet.of_discrete, hinv⟩

/-- Finitely generated groups of subexponential word growth are amenable. -/
theorem amenable_of_subexponential_growth
    (h : HasSubexponentialGrowth (fun n ↦ {g | P.wordLength g ≤ n}.ncard)) :
    ∃ m : Set G → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (g : G) (s : Set G), m (g • s) = m s :=
  P.amenableAction_of_subexponential_growth (1 : G) (h.mono (P.ncard_schreierBall_le 1))

end Group.Generators
