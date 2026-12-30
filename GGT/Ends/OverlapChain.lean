/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.QNormal

/-!
# Chains of cosets with infinite stabilizer intersections

**Sources.** Peterson and Thom,
[§5.1](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18),
define q-normality. Uschold,
[Lemmas 4.1 and 5.1](https://ems.press/content/serial-article-files/51229#page=8),
constructs connected graphs on cosets and conjugates. We use
nonempty chains of representatives and allow repeated vertices.
-/

@[expose] public section

open Relation
open scoped Pointwise

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}

/-- The stabilizers of the indicated left cosets meet in an infinite group. -/
def Overlap (A : Subgroup G) (x y : G) : Prop :=
  Infinite ↥(MulAut.conj x • A ⊓ MulAut.conj y • A)

theorem overlap_mul_iff (A : Subgroup G) (x y : G) :
    A.Overlap x (x * y) ↔ Infinite ↥(A ⊓ MulAut.conj y • A) := by
  have he := (equivSMul (MulAut.conj x) (A ⊓ MulAut.conj y • A)).toEquiv.infinite_iff
  rw [smul_inf, ← mul_smul, ← map_mul] at he
  exact he.symm

theorem overlap_iff (A : Subgroup G) (x y : G) :
    A.Overlap x y ↔ Infinite ↥(A ⊓ MulAut.conj (x⁻¹ * y) • A) := by
  simpa only [mul_inv_cancel_left] using A.overlap_mul_iff x (x⁻¹ * y)

theorem overlap_self_iff (A : Subgroup G) (x : G) : A.Overlap x x ↔ Infinite A := by
  rw [overlap_iff]
  simp

theorem Overlap.symm {x y : G} (h : A.Overlap x y) : A.Overlap y x := by
  unfold Overlap at *
  rwa [inf_comm]

theorem isQNormal_iff_chains :
    A.IsQNormal ↔ ∀ x y, TransGen A.Overlap x y := by
  constructor
  · rintro ⟨ha, hg⟩ x y
    have h : x⁻¹ * y ∈ closure {g : G | Infinite ↥(A ⊓ MulAut.conj g • A)} := by
      rw [hg]
      exact mem_top _
    have he : TransGen A.Overlap x (x * (x⁻¹ * y)) := by
      refine closure_induction_right (p := fun z _ ↦ TransGen A.Overlap x (x * z))
        (by rw [mul_one]; exact .single ((A.overlap_self_iff x).mpr ha)) ?_ ?_ h
      · intro a _ b hb ih
        rw [← mul_assoc]
        exact ih.tail ((A.overlap_mul_iff _ _).mpr hb)
      intro a _ b hb ih
      rw [← mul_assoc]
      apply ih.tail
      have hm := (A.overlap_mul_iff (x * a * b⁻¹) b).mpr hb
      rw [inv_mul_cancel_right] at hm
      exact hm.symm
    rwa [mul_inv_cancel_left] at he
  intro h
  let U := {g : G | Infinite ↥(A ⊓ MulAut.conj g • A)}
  have aux (x y : G) (e : TransGen A.Overlap x y) :
      Infinite A ∧ x⁻¹ * y ∈ closure U := by
    induction e with
    | @single b h =>
      have hh := (A.overlap_iff x b).mp h
      exact ⟨Infinite.of_injective _
        (inclusion_injective (show A ⊓ MulAut.conj (x⁻¹ * b) • A ≤ A from inf_le_left)),
        subset_closure hh⟩
    | @tail b c _ h ih =>
      have he : b⁻¹ * c ∈ closure U := subset_closure ((A.overlap_iff b c).mp h)
      exact ⟨ih.1, by simpa [mul_assoc] using (closure U).mul_mem ih.2 he⟩
  refine ⟨(aux 1 1 (h 1 1)).1, top_unique fun x _ ↦ ?_⟩
  simpa only [inv_one, one_mul] using (aux 1 x (h 1 x)).2

theorem IsQNormal.transfer (ha : A.IsQNormal) {R : G → H → Prop}
    (hl : ∀ x, ∃ y, R x y) (hr : ∀ y, ∃ x, R x y)
    (he : ∀ {x y u v}, R x u → R y v → A.Overlap x y → B.Overlap u v) :
    B.IsQNormal := by
  have aux (x y : G) (h : TransGen A.Overlap x y) (u v : H) (hu : R x u) (hv : R y v) :
      TransGen B.Overlap u v := by
    induction h generalizing u v with
    | single h => exact .single (he hu hv h)
    | @tail b c _ h ih =>
      obtain ⟨w, hw⟩ := hl b
      exact (ih u w hu hw).tail (he hw hv h)
  rw [isQNormal_iff_chains] at ha ⊢
  intro u v
  obtain ⟨x, hx⟩ := hr u
  obtain ⟨y, hy⟩ := hr v
  exact aux x y (ha x y) u v hx hy

end Subgroup
