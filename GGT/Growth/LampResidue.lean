/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampSpeed

/-!
# Collecting lamps along cursor orbits

**Source.** Mercier, *Conjugacy growth series of some wreath products*,
[Lemma 3.1, Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
group the lamps by cosets of the cursor subgroup. For integer lamps on the
integer line we move a lamp through any multiple of the cursor displacement
by conjugation. This gives a representative in one fundamental interval.
-/

@[expose] public section

namespace RestrictedWreath

open Function Multiplicative

section Transfer

variable {A Q : Type*} [CommGroup A] [Group Q]

/-- A single lamp can move one cursor displacement by conjugating the whole element. -/
theorem isConj_lamp_step (x : RestrictedWreath A Q) (q : Q) (a : A) :
    IsConj (lamp A Q q a * x) (lamp A Q (x.val.right * q) a * x) := by
  apply isConj_iff.mpr
  refine ⟨(lamp A Q q a)⁻¹, ?_⟩
  rw [inv_mul_cancel_left, inv_inv]
  apply Subtype.ext
  ext i
  · by_cases hi : i = x.val.right * q
    · simp [hi, mul_comm]
    · have h : x.val.right⁻¹ * i ≠ q := mt inv_mul_eq_iff_eq_mul.mp hi
      simp [hi, h]
  · simp

/-- Iterating the transfer works for negative as well as positive powers. -/
theorem isConj_lamp_zpow (x : RestrictedWreath A Q) (q : Q) (a : A) (n : ℤ) :
    IsConj (lamp A Q q a * x) (lamp A Q (x.val.right ^ n * q) a * x) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, one_mul]
  | succ i ih =>
    apply ih.trans
    rw [add_comm, zpow_add, zpow_one, mul_assoc]
    exact isConj_lamp_step _ _ _
  | pred i ih =>
    apply ih.trans
    apply IsConj.symm
    have h := isConj_lamp_step x (x.val.right ^ (-(i : ℤ) - 1) * q) a
    have e := zpow_add x.val.right (1 : ℤ) (-(i : ℤ) - 1)
    rw [zpow_one, add_comm, sub_add_cancel] at e
    rwa [← mul_assoc, ← e] at h

end Transfer

local notation "D" => Multiplicative ℤ
local notation "W" => RestrictedWreath D D

/-- Total signed adjustment at the sites congruent to `r` modulo `d`. -/
noncomputable def residueSum (x : W) (d r : ℤ) : ℤ :=
  ∑ᶠ i, if i.toAdd % d = r then (x.val.left i).toAdd else 0

theorem residueSum_lamp_mul (q a : D) (x : W) (d r : ℤ) :
    residueSum (lamp D D q a * x) d r =
      (if q.toAdd % d = r then a.toAdd else 0) + residueSum x d r := by
  classical
  let single (i : D) := if i = q then (if q.toAdd % d = r then a.toAdd else 0) else 0
  have hs : HasFiniteSupport single := by
    apply (Set.finite_singleton q).subset
    intro i hi
    exact of_not_not fun h ↦ hi (ite_eq_right h)
  have ht : ∑ᶠ i, single i = (if q.toAdd % d = r then a.toAdd else 0) := by
    rw [finsum_eq_single _ q (fun i hi ↦ ite_eq_right hi)]
    simp
  have hx : HasFiniteSupport (fun i : D ↦
      if i.toAdd % d = r then (x.val.left i).toAdd else 0) := by
    apply (show (mulSupport x.val.left).Finite from x.property).subset
    intro i hi
    change (if i.toAdd % d = r then (x.val.left i).toAdd else 0) ≠ 0 at hi
    exact fun he ↦ hi (by simp [he])
  unfold residueSum
  rw [← ht, ← finsum_add_distrib hs hx]
  apply finsum_congr
  intro i
  by_cases hi : i = q
  · by_cases hr : q.toAdd % d = r <;> simp [single, hi, hr]
  · simp [single, hi]

/-- The integer lamps lie in the indicated half-open interval. -/
def InLampInterval (x : W) (a b : ℤ) : Prop :=
  ∀ i : D, x.val.left i ≠ 1 → a ≤ i.toAdd ∧ i.toAdd < b

/-- Every nonzero displacement admits a conjugate supported on consecutive residues.
Each signed total remains unchanged, including totals that vanish by cancellation. -/
theorem exists_isConj_interval (x : W) {d : ℤ} (hx : x.val.right.toAdd = d)
    (hd : d ≠ 0) :
    ∃ y : W, IsConj x y ∧ y.val.right.toAdd = d ∧ InLampInterval y 0 |d| ∧
      ∀ r : ℤ, residueSum y d r = residueSum x d r := by
  classical
  have hfin : (mulSupport x.val.left).Finite := x.property
  suffices ∀ s : Finset D, (∀ i : D, x.val.left i ≠ 1 → i ∉ s →
      0 ≤ i.toAdd ∧ i.toAdd < |d|) →
      ∃ y : W, IsConj x y ∧ y.val.right.toAdd = d ∧ InLampInterval y 0 |d| ∧
        ∀ r : ℤ, residueSum y d r = residueSum x d r by
    exact this hfin.toFinset fun i hi h ↦ (h (hfin.mem_toFinset.mpr hi)).elim
  clear hfin
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    exact ⟨x, .refl _, hx, fun i hi ↦ hs i hi (Finset.notMem_empty _), fun _ ↦ rfl⟩
  | @insert q s _ ih =>
    intro hs
    let a := x.val.left q
    let b := ofAdd (q.toAdd % d)
    let u := lamp D D q a⁻¹ * x
    let v := lamp D D b a * u
    have hu : u.val.right.toAdd = d := by simp [u, hx]
    have hv : v.val.right.toAdd = d := by simp [v, hu]
    have he : lamp D D q a * u = x := by simp [u]
    have hc : IsConj x v := by
      have e : u.val.right ^ (-(q.toAdd / d)) * q = b := by
        apply toAdd.injective
        simp only [toAdd_mul, toAdd_zpow, zsmul_eq_mul, Int.cast_id, hu, b, toAdd_ofAdd]
        rw [neg_mul, mul_comm, neg_add_eq_sub]
        exact (eq_sub_iff_add_eq.mpr (Int.emod_add_mul_ediv _ _)).symm
      have h := isConj_lamp_zpow u q a (-(q.toAdd / d))
      rwa [he, e] at h
    have hs' : ∀ i : D, v.val.left i ≠ 1 → i ∉ s → 0 ≤ i.toAdd ∧ i.toAdd < |d| := by
      intro i hi his
      by_cases hb : i = b
      · rw [hb]
        exact ⟨Int.emod_nonneg _ hd, Int.emod_lt_abs _ hd⟩
      by_cases hq : i = q
      · subst i
        simp [v, u, a, hb] at hi
      · apply hs i _ (by simp [his, hq])
        simpa [v, u, hb, hq] using hi
    obtain ⟨y, hy, hpos, hl, hr⟩ := ih v hv hs'
    refine ⟨y, hc.trans hy, hpos, hl, fun r ↦ ?_⟩
    rw [hr, ← he]
    change residueSum (lamp D D b a * u) d r = _
    rw [residueSum_lamp_mul b a u, residueSum_lamp_mul q a u]
    simp [b]

/-- On a fundamental interval the signed sum in each class is its only possible lamp. -/
theorem InLampInterval.residueSum_eq {x : W} {d : ℤ} (h : InLampInterval x 0 |d|)
    (r : ℤ) : residueSum x d r = (x.val.left (ofAdd r)).toAdd := by
  have hr (i : D) (hi : x.val.left i ≠ 1) : i.toAdd % d = i.toAdd := by
    rw [← Int.emod_abs]
    exact Int.emod_eq_of_lt (h i hi).1 (h i hi).2
  unfold residueSum
  rw [finsum_eq_single _ (ofAdd r)]
  · by_cases hi : x.val.left (ofAdd r) = 1
    · simp [hi]
    · exact ite_eq_left (hr _ hi)
  · intro i hi
    by_cases he : x.val.left i = 1
    · simp [he]
    · rw [hr i he]
      exact ite_eq_right fun h ↦ hi (toAdd.injective h)

theorem InLampInterval.lampMass_eq_sum {x : W} {d : ℤ} (h : InLampInterval x 0 |d|) :
    lampMass x = ∑ r ∈ Finset.Ico 0 |d|, (residueSum x d r).natAbs := by
  simp only [lampMass, h.residueSum_eq]
  rw [← finsum_comp_equiv (ofAdd : ℤ ≃ D)]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact Finset.mem_Ico.mpr (h (ofAdd i) fun he ↦ hi (by simp [he]))

end RestrictedWreath
