/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.CayleyTree
public import GGT.Growth.Fibres
public import GGT.Growth.WordSphere

/-!
# Counting words in a free basis

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.1.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
and [Prop. 5.1.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=136).
We count fibres of the operation deleting the first letter. A finite sum for
ball growth also covers the empty basis and the infinite cyclic group.
-/

@[expose] public section

open Set

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

/-- Lifting a shortest word to the free group costs no additional letters. -/
theorem wordGrowth_le_freeGroup (n : ℕ) :
    P.wordGrowth n ≤ (FreeGroup.standardGenerators ι).wordGrowth n := by
  let S := FreeGroup.standardGenerators ι
  have hs := S.finite_wordBall n
  have h : {x | P.wordLength x ≤ n} ⊆ P.lift '' {x | S.wordLength x ≤ n} := by
    intro x hx
    obtain ⟨w, hw, he⟩ := (P.wordLength_le_iff x).mp hx
    refine ⟨FreeGroup.mk w, ?_, he⟩
    rw [mem_ofPred_eq, ← FreeGroup.standard_wordProd]
    exact (S.wordLength_wordProd_le _).trans hw
  exact (ncard_le_ncard h (hs.image _)).trans (ncard_image_le hs)

end Group.Generators

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Delete the first letter of the reduced representative. -/
def dropFirst (x : FreeGroup α) : FreeGroup α := mk x.toWord.tail

theorem toWord_dropFirst (x : FreeGroup α) : (dropFirst x).toWord = x.toWord.tail := by
  rw [dropFirst, toWord_mk]
  exact IsReduced.reduce_eq (List.IsChain.tail (isReduced_toWord (x := x)))

private def allowed (x : FreeGroup α) : Set (α × Bool) :=
  {a | x.toWord.head? ≠ some (a.1, !a.2)}

private theorem fibre_eq {x : FreeGroup α} {n : ℕ} (hx : x.toWord.length = n) :
    {y | y.toWord.length = n + 1 ∧ dropFirst y = x} =
      (fun a ↦ mk [a] * x) '' allowed x := by
  ext y
  constructor
  · rintro ⟨hy, rfl⟩
    cases he : y.toWord with
    | nil => simp [he] at hy
    | cons a w =>
      obtain ⟨i, b⟩ := a
      have hm : mk [(i, b)] * dropFirst y = y := by
        rw [dropFirst, he, mul_mk]
        exact (congrArg mk he.symm).trans mk_toWord
      refine ⟨(i, b), ?_, hm⟩
      change (dropFirst y).toWord.head? ≠ some (i, !b)
      intro h
      have hl := toWord_mk_mul_eq i b (dropFirst y)
      rw [hm, ite_eq_left h] at hl
      have := congrArg List.length hl
      rw [List.length_tail] at this
      omega
  · rintro ⟨⟨i, b⟩, ha, rfl⟩
    have he := toWord_mk_mul_eq i b x
    rw [ite_eq_right (show x.toWord.head? ≠ some (i, !b) from ha)] at he
    simp [dropFirst, he, hx, mk_toWord]

private theorem allowed_card (x : FreeGroup α) :
    (allowed x).ncard = if x.toWord.length = 0 then 2 * Nat.card α else 2 * Nat.card α - 1 := by
  have h : (univ : Set (α × Bool)).ncard = 2 * Nat.card α := by
    rw [ncard_univ, Nat.card_prod, Nat.mul_comm]
    simp
  cases he : x.toWord with
  | nil =>
    have ha : allowed x = univ := by ext; simp [allowed, he]
    simp [ha, h]
  | cons a w =>
    obtain ⟨i, b⟩ := a
    have ha : allowed x = univ \ {(i, !b)} := by
      ext ⟨j, c⟩
      cases b <;> cases c <;> simp [allowed, he] <;> grind
    rw [ha, ncard_sdiff_singleton_of_mem (mem_univ _), h]
    simp

variable [Finite α]

private theorem sphere_step (n : ℕ) :
    {y : FreeGroup α | y.toWord.length = n + 1}.ncard =
      (if n = 0 then 2 * Nat.card α else 2 * Nat.card α - 1) *
        {x : FreeGroup α | x.toWord.length = n}.ncard := by
  have fin (r : ℕ) : {x : FreeGroup α | x.toWord.length = r}.Finite := by
    simpa only [Group.Generators.wordSphere, standard_wordLength] using
      (standardGenerators α).finite_wordSphere r
  have hm : MapsTo dropFirst {y : FreeGroup α | y.toWord.length = n + 1}
      {x | x.toWord.length = n} := by
    intro y hy
    simp only [mem_ofPred_eq, toWord_dropFirst, List.length_tail] at hy ⊢
    omega
  refine hm.ncard_eq_mul_of_fibres (fin _) (fin _) ?_
  intro x hx
  have hinj : Function.Injective (fun a : α × Bool ↦ mk [a] * x) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have he := congrArg toWord (mul_right_cancel h)
    simpa using he
  simp only [mem_ofPred_eq] at hx ⊢
  rw [fibre_eq hx, ncard_image_of_injective _ hinj, allowed_card, hx]

/-- There are two signs per letter and one forbidden continuation after the first step. -/
theorem ncard_wordSphere_succ (α : Type*) [Finite α] (n : ℕ) :
    {x | (standardGenerators α).wordLength x = n + 1}.ncard =
      2 * Nat.card α * (2 * Nat.card α - 1) ^ n := by
  classical
  simp only [standard_wordLength]
  induction n with
  | zero =>
    rw [sphere_step]
    simp [toWord_eq_nil_iff]
  | succ n ih =>
    rw [sphere_step, ite_eq_right (Nat.succ_ne_zero _), ih, pow_succ]
    ac_rfl

/-- The ball includes the identity and the first `r` spheres. -/
theorem standard_wordGrowth (α : Type*) [Finite α] (r : ℕ) :
    (standardGenerators α).wordGrowth r =
      1 + ∑ n ∈ Finset.range r, 2 * Nat.card α * (2 * Nat.card α - 1) ^ n := by
  induction r with
  | zero => simp [Group.Generators.wordGrowth]
  | succ r ih =>
    rw [Group.Generators.wordGrowth_succ, ih, ncard_wordSphere_succ, Finset.sum_range_succ,
      Nat.add_assoc]

end FreeGroup
