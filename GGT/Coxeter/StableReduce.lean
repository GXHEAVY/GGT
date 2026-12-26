/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableCounts
public import GGT.Coxeter.StableEvaluator
public import GGT.Coxeter.Star
import Mathlib.Data.List.GetD

/-!
# Evaluating right-angled speed from the matrix and word

**Source.** [Green's normal form theorem via Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
describes reduction by syllable shuffles and mergers in graph products.
We move a letter through the initial commuting letters of a reduced word,
cancelling a matching letter if reached. The correctness proof uses
inversions and the centraliser of a simple reflection.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} [DecidableEq B] (M : CoxeterMatrix B)

/-- Insert one letter at the left of a reduced word, shuffling it right
until it cancels or meets a noncommuting letter. -/
def insertLetter (i : B) : List B → List B
  | [] => [i]
  | j :: l => if i = j then l else if M i j = 2 then j :: insertLetter i l else i :: j :: l

/-- Reduce a right-angled expression without group operations. -/
def reduceRightAngled : List B → List B
  | [] => []
  | i :: l => M.insertLetter i (reduceRightAngled l)

/-- The stable length of a right-angled word from reductions of it and its square. -/
def rightAngledSpeed (l : List B) : ℕ :=
  CoxeterSystem.squareCount (M.reduceRightAngled l) (M.reduceRightAngled (l ++ l))

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (hr : M.IsRightAngled)

include hr in
/-- A noncommuting pair is detected by mapping it to two transpositions
and all other generators to the identity. -/
theorem not_commute_of_zero {i j : B} (hm : M i j = 0) :
    ¬Commute (cs.simple i) (cs.simple j) := by
  classical
  have hij : i ≠ j := by rintro rfl; simp at hm
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p (k : B) := if k = i then a else if k = j then b else 1
  have hs (k : B) : p k * p k = 1 := by unfold p; split_ifs <;> decide
  have hc (k r : B) (hkr : M k r = 2) : Commute (p k) (p r) := by
    by_cases hk : k = i ∨ k = j
    · by_cases h : r = i ∨ r = j
      · rcases hk with rfl | rfl <;> rcases h with rfl | rfl <;>
          first | exact .refl _ | exact False.elim (by grind [CoxeterMatrix.symmetric])
      · rw [show p r = 1 by simp [p, (not_or.mp h).1, (not_or.mp h).2]]
        exact .one_right _
    · rw [show p k = 1 by simp [p, (not_or.mp hk).1, (not_or.mp hk).2]]
      exact .one_left _
  intro h
  have he := h.map (cs.lift ⟨p, liftable_of_rightAngled hr p hs hc⟩)
  rw [cs.lift_apply_simple, cs.lift_apply_simple] at he
  have hi : p i = a := by simp [p]
  have hj : p j = b := by simp [p, hij.symm]
  rw [hi, hj] at he
  exact (show a * b ≠ b * a by decide) he.eq

private theorem reduced_cons_iff {l : List B} (hl : cs.IsReduced l) (i : B) :
    cs.IsReduced (i :: l) ↔ cs.simple i ∉ cs.leftInversions (cs.wordProd l) := by
  rw [IsReduced, wordProd_cons, List.length_cons, ← hl.eq, Nat.add_comm]
  conv_lhs => rhs; lhs; rw [← cs.length_simple i]
  rw [cs.length_mul_eq_iff_disjoint, inv_simple, leftInversions_simple, Set.disjoint_singleton_left]

include hr in
private theorem reduced_of_block {l : List B} {i j : B}
    (hl : cs.IsReduced (j :: l)) (hm : M i j = 0) : cs.IsReduced (i :: j :: l) := by
  rw [cs.reduced_cons_iff hl, cs.leftInversions_wordProd hl]
  intro h
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
  have hk' : k < (j :: l).length := by simpa using hk
  rw [← List.getD_eq_getElem _ 1 hk, cs.getD_leftInvSeq, List.getElem?_eq_getElem hk',
    Option.map_some, Option.getD_some, mul_inv_eq_iff_eq_mul] at he
  obtain ⟨heq, hc⟩ := (cs.simple_mul_wordProd_eq_iff hr _ (hl.take k)).mp he.symm
  apply cs.not_commute_of_zero hr hm
  rw [← heq] at hc
  cases k with
  | zero =>
    change i = j at heq
    rw [heq]
  | succ k => exact hc j (by simp)

variable [DecidableEq B]

theorem wordProd_insertLetter (i : B) (l : List B) :
    cs.wordProd (M.insertLetter i l) = cs.simple i * cs.wordProd l := by
  induction l with
  | nil => simp [CoxeterMatrix.insertLetter, wordProd_cons]
  | cons j l ih =>
    rw [CoxeterMatrix.insertLetter]
    split
    · next he => rw [he, wordProd_cons, simple_mul_simple_cancel_left]
    · split
      · next h => rw [wordProd_cons, ih, wordProd_cons, (cs.commute_of_two h).left_comm]
      · rw [wordProd_cons]

include hr

theorem isReduced_insertLetter {l : List B} (hl : cs.IsReduced l) (i : B) :
    cs.IsReduced (M.insertLetter i l) := by
  induction l with
  | nil => simp [CoxeterMatrix.insertLetter, IsReduced, wordProd_cons, length_simple]
  | cons j l ih =>
    have ht : cs.IsReduced l := hl.drop 1
    rw [CoxeterMatrix.insertLetter]
    split
    · exact ht
    · next hij =>
      split
      · next hm =>
        have hs : cs.simple i ≠ cs.simple j := by
          intro h
          have he := (cs.simple_mul_wordProd_eq_iff hr j (l := []) (by simp [IsReduced])).mp
            (by simpa using h)
          exact hij he.1
        have hf : cs.simple j ∉ cs.leftInversions (cs.wordProd l) :=
          (cs.reduced_cons_iff ht _).mp hl
        rw [cs.reduced_cons_iff (ih ht), cs.wordProd_insertLetter, cs.leftInversions_mul,
          cs.leftInversions_simple]
        intro h
        rcases Set.symmDiff_subset_union h with he | ⟨u, hu, he⟩
        · exact hs (Set.mem_singleton_iff.mp he).symm
        have hc : MulAut.conj (cs.simple i) (cs.simple j) = cs.simple j := by
          rw [MulAut.conj_apply, (cs.commute_of_two hm).eq, mul_inv_cancel_right]
        exact hf (((MulAut.conj _).injective (he.trans hc.symm)) ▸ hu)
      · next hm => exact cs.reduced_of_block hr hl ((hr i j hij).resolve_right hm)

/-- Reduction preserves the product and outputs a shortest expression. -/
theorem reduceRightAngled_spec (l : List B) :
    cs.IsReduced (M.reduceRightAngled l) ∧
      cs.wordProd (M.reduceRightAngled l) = cs.wordProd l := by
  induction l with
  | nil => simp [CoxeterMatrix.reduceRightAngled, IsReduced]
  | cons i l ih =>
    rw [CoxeterMatrix.reduceRightAngled, cs.wordProd_insertLetter, ih.2, wordProd_cons]
    exact ⟨cs.isReduced_insertLetter hr ih.1 _, rfl⟩

theorem length_wordProd_eq_reduced_length (l : List B) :
    cs.length (cs.wordProd l) = (M.reduceRightAngled l).length := by
  obtain ⟨hl, he⟩ := cs.reduceRightAngled_spec hr l
  rw [← he, hl.eq]

/-- Compute stable length in an arbitrary right-angled system directly
from the word and matrix. No equality test on W is needed. -/
theorem rightAngledSpeed_eq (l : List B) :
    (M.rightAngledSpeed l : ℝ) = cs.generators.stableWordLength (cs.wordProd l) := by
  obtain ⟨hl, he⟩ := cs.reduceRightAngled_spec hr l
  obtain ⟨hk, he'⟩ := cs.reduceRightAngled_spec hr (l ++ l)
  rw [← he]
  exact (cs.stableWordLength_eq_squareCount hr hl hk (by
    rw [he', he, wordProd_append, sq])).symm

theorem isStraight_iff_rightAngledSpeed (l : List B) :
    cs.IsStraight (cs.wordProd l) ↔ M.rightAngledSpeed l = (M.reduceRightAngled l).length := by
  rw [cs.isStraight_iff_stableWordLength_eq, ← cs.rightAngledSpeed_eq hr,
    cs.length_wordProd_eq_reduced_length hr, Nat.cast_inj]

end CoxeterSystem
