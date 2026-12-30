/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.IntegerGrid
public import GGT.Metric.DualRestriction

/-!
# Integer coordinates and distinct slopes

**Source.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4),
recalls the cubulation from distinct slopes on a torus. Here we work with
integer thresholds on an additive group and characterize when restriction
retains every pair of sides of the ambient grid. See Hruska and Wise,
[Construction 3.2(2)](https://arxiv.org/pdf/1209.1074#page=16) and the
[discussion of duplicate walls](https://arxiv.org/pdf/1209.1074#page=17).
-/

@[expose] public section

open SimpleGraph WallDual

namespace IntegerSlopes

variable {A ι : Type*} [AddCommGroup A] (F : ι → A →+ ℤ)

def coords (x : A) (i : ι) : ℤ := F i x

/-- Each form is primitive and no two have comparable kernels. -/
structure IndependentPairs : Prop where
  onto : ∀ i, Function.Surjective (F i)
  separate : ∀ i j, i ≠ j → ∃ u, F i u = 0 ∧ 0 < F j u

theorem of_pairs (h : RealizesPairs axisWalls (coords F)) : IndependentPairs F := by
  constructor
  · intro i k
    obtain ⟨v, a, b⟩ := h (fun _ ↦ k) (i, k - 1) (i, k)
    change k - 1 < F i v ↔ k - 1 < k at a
    change k < F i v ↔ k < k at b
    exact ⟨v, by omega⟩
  · intro i j hij
    obtain ⟨v, a, b⟩ := h (fun _ ↦ 1) (i, 0) (j, 0)
    have hv : 0 < F i v := a.mpr (show (0 : ℤ) < 1 from zero_lt_one)
    have hv' : 0 < F j v := b.mpr (show (0 : ℤ) < 1 from zero_lt_one)
    classical
    obtain ⟨w, c, d⟩ := h (fun k ↦ if k = i then 1 else 0) (i, 0) (j, 0)
    have hw : 0 < F i w := c.mpr (by simp [axisWalls])
    have hw' : F j w ≤ 0 := le_of_not_gt fun hpos ↦ by
      simpa [axisWalls, Ne.symm hij] using d.mp hpos
    refine ⟨F i w • v - F i v • w, ?_, ?_⟩
    · simp [map_zsmul, mul_comm]
    · rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hv.le hw').trans_lt (mul_pos hw hv'))

theorem pairs (h : IndependentPairs F) : RealizesPairs axisWalls (coords F) := by
  rintro x ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨v, hv⟩ := h.onto i (x i)
  change ∃ w, (a < F i w ↔ a < x i) ∧ (b < F j w ↔ b < x j)
  by_cases he : i = j
  · subst j
    exact ⟨v, by rw [hv], by rw [hv]⟩
  obtain ⟨u, hi, hj⟩ := h.separate i j he
  let k := |b - F j v| + 1
  have hk0 : 0 ≤ k := add_nonneg (abs_nonneg _) zero_le_one
  have hk : |b - F j v| < k * F j u :=
    (lt_add_one _).trans_le (le_mul_of_one_le_right hk0 (by omega))
  by_cases hb : b < x j
  · refine ⟨v + k • u, by simp [hi, hv], ?_⟩
    rw [map_add, map_zsmul, zsmul_eq_mul, Int.cast_id]
    have := le_abs_self (b - F j v)
    omega
  · refine ⟨v - k • u, by simp [hi, hv], ?_⟩
    rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id]
    have := neg_le_abs (b - F j v)
    omega

theorem pairs_iff : RealizesPairs axisWalls (coords F) ↔ IndependentPairs F :=
  ⟨of_pairs F, pairs F⟩

variable [Fintype ι]

noncomputable def dualIso (h : IndependentPairs F) (o : A) :
    WallDual.graph (axisWalls ∘ coords F) o ≃g IntegerGrid.graph ι :=
  (pairs F h).completion (IntegerGrid.steps ι).isWallMap (IntegerGrid.isMedianGraph ι) o

def point (o x : A) : Vertex (axisWalls ∘ coords F) o :=
  ⟨axisWalls (coords F x), fun _ _ ↦ ⟨x, Iff.rfl, Iff.rfl⟩,
    ((IntegerGrid.steps ι).isWallMap.count
      ((IntegerGrid.steps ι).connected (coords F x) (coords F o))).1⟩

theorem dualIso_point (h : IndependentPairs F) (o x : A) :
    dualIso F h o (point F o x) = coords F x := by
  let e := principalIso (IntegerGrid.steps ι).isWallMap (IntegerGrid.isMedianGraph ι) (coords F o)
  exact e.symm_apply_apply (coords F x)

theorem dist_point (h : IndependentPairs F) (o x y : A) :
    (WallDual.graph (axisWalls ∘ coords F) o).dist (point F o x) (point F o y) =
      taxi (coords F x) (coords F y) := by
  rw [← (dualIso F h o).dist_eq, dualIso_point, dualIso_point, (IntegerGrid.steps ι).dist]
  rfl

end IntegerSlopes
