/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Combinatorics.Matching
public import GGT.Metric.QuasiIsometryDoubling

/-!
# Bounded displacement with prescribed fibre size

**Source.** F. M. Schneider, [proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
We work with metric neighbourhoods. Removing the starting set before
applying Hall gives a map without fixed points. Longer cycles may remain.
-/

public section

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Match any positive number of copies without matching a point to itself. -/
theorem HasDoublingCondition.exists_equiv_copies (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) {d : ℕ} (hd : 0 < d) :
    ∃ (r : ℕ) (e : Fin d × X ≃ X), ∀ p, p.2 ≠ e p ∧ dist p.2 (e p) ≤ r := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨r, hr⟩ := h.amplify (d + 1)
  obtain ⟨_, hb⟩ := hx r
  refine ⟨r, Set.exists_equiv_copies (Fin d) (fun x y : X ↦ x ≠ y ∧ dist x y ≤ r)
    (fun x y h ↦ ⟨h.1.symm, (dist_comm _ _).trans_le h.2⟩) ?_ ?_⟩
  · exact fun x ↦ (hb x).1.subset fun y hy ↦
      mem_closedBall.mpr ((dist_comm y x).trans_le hy.2)
  intro s
  obtain ⟨t, ht, hdist⟩ := hr s
  refine ⟨t \ s, ?_, fun y hy ↦ ?_⟩
  · rw [Fintype.card_fin]
    rw [Nat.succ_mul] at ht
    exact (Nat.le_sub_of_add_le ht).trans (Finset.le_card_sdiff _ _)
  · obtain ⟨hyt, hys⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hxs, hxy⟩ := hdist y hyt
    exact ⟨x, hxs, fun he ↦ hys (he ▸ hxs), hxy⟩

/-- Each point has exactly d preimages, and all are within a fixed distance. -/
theorem HasDoublingCondition.exists_fixedPointFree_of_card_fibre (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) {d : ℕ} (hd : 0 < d) :
    ∃ (r : ℕ) (f : X → X), ∀ x, f x ≠ x ∧ dist x (f x) ≤ r ∧
      Nat.card {y // f y = x} = d := by
  obtain ⟨r, e, he⟩ := h.exists_equiv_copies hx hd
  let f := fun y ↦ (e.symm y).2
  refine ⟨r, f, fun x ↦ ?_⟩
  have h' := he (e.symm x)
  rw [e.apply_symm_apply] at h'
  refine ⟨h'.1, (dist_comm _ _).trans_le h'.2, ?_⟩
  let b : {y // f y = x} ≃ Fin d :=
    { toFun := fun y ↦ (e.symm y.val).1
      invFun := fun i ↦ ⟨e (i, x), by simp [f]⟩
      left_inv := fun y ↦ Subtype.ext (by
        change e ((e.symm y.val).1, x) = y.val
        exact (congrArg e (show ((e.symm y.val).1, x) = e.symm y.val from
          Prod.ext rfl y.property.symm)).trans (e.apply_symm_apply _))
      right_inv := fun i ↦ by simp }
  exact (Nat.card_congr b).trans (Nat.card_fin d)

/-- Two disjoint choices of preimage already suffice for doubling. -/
theorem hasDoublingCondition_of_injective_copies {r : ℕ} {u : Bool × X → X}
    (hi : Function.Injective u) (hu : ∀ p, dist p.2 (u p) ≤ r) : HasDoublingCondition X := by
  classical
  refine ⟨r, fun s ↦ ⟨(Finset.univ ×ˢ s).image u, ?_, fun y hy ↦ ?_⟩⟩
  · simp [Finset.card_image_of_injective _ hi]
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨p.2, (Finset.mem_product.mp hp).2, hu p⟩

/-- No upper bound on the fibre size or the ball sizes is needed in this direction. -/
theorem hasDoublingCondition_of_nontrivial_fibres {r : ℕ} (f : X → X)
    (hf : ∀ x, dist x (f x) ≤ r) (ht : ∀ x, Nontrivial {y // f y = x}) :
    HasDoublingCondition X := by
  have aux (x : X) : ∃ u : Bool → {y // f y = x}, Function.Injective u := by
    let := ht x
    obtain ⟨a, b, hab⟩ := exists_pair_ne {y // f y = x}
    refine ⟨fun t ↦ cond t a b, ?_⟩
    intro i j h
    cases i <;> cases j <;> simp_all [Ne.symm hab]
  choose u hu using aux
  let v (p : Bool × X) := (u p.2 p.1).val
  have hv (p : Bool × X) : f (v p) = p.2 := (u p.2 p.1).property
  apply hasDoublingCondition_of_injective_copies (r := r) (u := v)
  · rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hxy : x = y := (hv (i, x)).symm.trans ((congrArg f he).trans (hv (j, y)))
    subst y
    exact Prod.ext (hu x (Subtype.ext he)) rfl
  · intro p
    simpa only [hv, dist_comm (v p)] using hf (v p)

/-- Nonamenability in terms of a fixed-point-free map of any prescribed multiplicity. -/
theorem hasDoublingCondition_iff_card_fibre (hx : UniformlyLocallyFinite X)
    {d : ℕ} (hd : 2 ≤ d) :
    HasDoublingCondition X ↔ ∃ (r : ℕ) (f : X → X), ∀ x, f x ≠ x ∧ dist x (f x) ≤ r ∧
      Nat.card {y // f y = x} = d := by
  refine ⟨fun h ↦ h.exists_fixedPointFree_of_card_fibre hx (by omega), ?_⟩
  rintro ⟨r, f, hf⟩
  apply hasDoublingCondition_of_nontrivial_fibres f (fun x ↦ (hf x).2.1)
  intro x
  have hc := (hf x).2.2
  have hp : 0 < Nat.card {y // f y = x} := by omega
  by_contra! hs
  have he := Nat.card_eq_one_iff_unique.mpr ⟨hs, (Nat.card_pos_iff.mp hp).1⟩
  omega

end Metric
