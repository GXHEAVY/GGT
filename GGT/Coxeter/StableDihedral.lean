/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableLength
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The first shortening of a dihedral word

**Sources.** Mathlib gives
[the inversion labels of alternating words](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Inversion.lean)
and [the order of a rotation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L187).
We use them to locate the first power of a pair of simple reflections
that is shorter than its written length. The matrix entry matters even
when the rank and the word length are fixed.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem length_pow_simple_mul_simple_iff (i j : B) (n : ℕ) :
    cs.length ((cs.simple i * cs.simple j) ^ n) = 2 * n ↔
      orderOf (cs.simple i * cs.simple j) = 0 ∨ 2 * n ≤ orderOf (cs.simple i * cs.simple j) := by
  have h : cs.wordProd (alternatingWord i j (2 * n)) = (cs.simple i * cs.simple j) ^ n := by
    rw [cs.prod_alternatingWord_eq_mul_pow, ite_eq_left (even_two_mul n),
      Nat.mul_div_cancel_left _ (by decide), one_mul]
  have ho : orderOf (cs.simple j * cs.simple i) = orderOf (cs.simple i * cs.simple j) := by
    simpa using orderOf_inv (cs.simple i * cs.simple j)
  let l := cs.leftInvSeq (alternatingWord i j (2 * n))
  have hl : l.length = 2 * n := by simp [l]
  have hg (k : Fin l.length) :
      l.get k = cs.simple i * (cs.simple j * cs.simple i) ^ (k : ℕ) :=
    cs.alternating_label i j n k (hl ▸ k.isLt)
  have he : cs.IsReduced (alternatingWord i j (2 * n)) ↔
      cs.length ((cs.simple i * cs.simple j) ^ n) = 2 * n := by
    rw [IsReduced, h, length_alternatingWord]
  rw [← he, cs.isReduced_iff_nodup_leftInvSeq, List.nodup_iff_injective_get]
  change Function.Injective l.get ↔ _
  rw [← ho]
  constructor
  · intro hi
    by_contra! h
    obtain ⟨h0, hlt⟩ := h
    let a : Fin l.length := ⟨orderOf (cs.simple j * cs.simple i), by omega⟩
    let b : Fin l.length := ⟨0, by omega⟩
    have e : l.get a = l.get b := by rw [hg, hg]; simp [a, b, pow_orderOf_eq_one]
    exact h0 (congrArg Fin.val (hi e))
  · intro h a b he
    rw [hg, hg, mul_left_cancel_iff, pow_inj_mod] at he
    apply Fin.ext
    rcases h with hz | hm
    · simpa [hz] using he
    · rwa [Nat.mod_eq_of_lt (a.isLt.trans_le (hl.le.trans hm)),
        Nat.mod_eq_of_lt (b.isLt.trans_le (hl.le.trans hm))] at he

section RankTwo

open DihedralGroup

variable {D : CoxeterMatrix (Fin 2)} (d : CoxeterSystem D W)

private def reflections (D : CoxeterMatrix (Fin 2)) (i : Fin 2) : DihedralGroup (D 0 1) :=
  sr (i.val : ZMod (D 0 1))

private theorem reflections_liftable (D : CoxeterMatrix (Fin 2)) :
    D.IsLiftable (reflections D) := by
  intro i j
  by_cases h : i = j
  · subst j; simp [reflections]
  fin_cases i <;> fin_cases j <;> try contradiction
  · simp [reflections]
  · change (reflections D 1 * reflections D 0) ^ D 1 0 = 1
    rw [D.symmetric 1 0]; simp [reflections]

/-- In rank two the exponent is sharp, including the infinite case encoded by zero. -/
theorem orderOf_pair : orderOf (d.simple 0 * d.simple 1) = D 0 1 := by
  apply Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (d.simple_mul_simple_pow 0 1))
  have h := orderOf_map_dvd (d.lift ⟨reflections D, reflections_liftable D⟩)
    (d.simple 0 * d.simple 1)
  simpa [reflections, orderOf_r_one] using h

theorem length_pow_pair_iff (n : ℕ) :
    d.length ((d.simple 0 * d.simple 1) ^ n) = 2 * n ↔ D 0 1 = 0 ∨ 2 * n ≤ D 0 1 := by
  rw [d.length_pow_simple_mul_simple_iff, d.orderOf_pair]

theorem stableWordLength_pair :
    d.generators.stableWordLength (d.simple 0 * d.simple 1) = if D 0 1 = 0 then 2 else 0 := by
  by_cases h : D 0 1 = 0
  · rw [ite_eq_left h]
    apply le_antisymm
    · have hs := d.generators.stableWordLength_le_length (d.simple 0 * d.simple 1)
      have hl := (d.length_pow_pair_iff 1).mpr (.inl h)
      rw [pow_one, Nat.mul_one] at hl
      rw [d.generators_wordLength, hl] at hs
      exact_mod_cast hs
    · apply d.generators.le_stableWordLength
      intro n
      rw [d.generators_wordLength, (d.length_pow_pair_iff n).mpr (.inl h)]
      simp
  · rw [ite_eq_right h, d.stableWordLength_eq_zero_iff_isOfFinOrder]
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨D 0 1, Nat.pos_of_ne_zero h, d.simple_mul_simple_pow 0 1⟩

end RankTwo


end CoxeterSystem
