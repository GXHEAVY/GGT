/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Integers
public import GGT.Growth.LampVisit

/-!
# Passing word tests to a restricted wreath product

**Source.** Miasnikov, Vassileva and Weiß,
[Lemma 3.1 and Theorem 3.2](https://arxiv.org/pdf/1612.05954#page=7)
reduce the word problem to the factors by collecting contributions to each site.
Their convention uses suffixes. With our left action a site is read from a prefix.
Here we verify a sequential Boolean test, without a circuit complexity claim.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

variable {D Q ι κ : Type*} [Group D] [Group Q]

/-- Read just the cursor letters of a signed word. -/
def cursorWord : List ((ι ⊕ κ) × Bool) → List (κ × Bool)
  | [] => []
  | (.inl _, _) :: w => cursorWord w
  | (.inr j, b) :: w => (j, b) :: cursorWord w

/-- Read the adjustments made at the site represented by `v`, in their original order.
After a move the site is described relative to the new cursor. -/
def lampWord (test : List (κ × Bool) → Bool) :
    List ((ι ⊕ κ) × Bool) → List (κ × Bool) → List (ι × Bool)
  | [], _ => []
  | (.inl i, b) :: w, v =>
    if test v then (i, b) :: lampWord test w v else lampWord test w v
  | (.inr j, b) :: w, v => lampWord test w ((j, !b) :: v)

/-- Test the final position and the lamps at every visited site. -/
def wreathWordTest (lampTest : List (ι × Bool) → Bool) (test : List (κ × Bool) → Bool)
    (w : List ((ι ⊕ κ) × Bool)) : Bool :=
  test (cursorWord w) && w.inits.all (fun u ↦ lampTest (lampWord test w (cursorWord u)))

section Correctness

variable (A : Group.Generators D ι) (B : Group.Generators Q κ)

local notation "P" => generators A B

theorem wordProd_cursorWord (w : List ((ι ⊕ κ) × Bool)) :
    B.wordProd (cursorWord w) = ((P).wordProd w).val.right := by
  induction w with
  | nil => simp [cursorWord]
  | cons a w ih =>
    obtain ⟨i | j, b⟩ := a <;> cases b <;>
      simp [cursorWord, Group.Generators.wordProd_cons, ih, generators]

theorem wordProd_lampWord (test : List (κ × Bool) → Bool)
    (ht : ∀ v, test v = true ↔ B.wordProd v = 1)
    (w : List ((ι ⊕ κ) × Bool)) (v : List (κ × Bool)) :
    A.wordProd (lampWord test w v) = ((P).wordProd w).val.left (B.wordProd v) := by
  induction w generalizing v with
  | nil => simp [lampWord]
  | cons a w ih =>
    obtain ⟨i | j, b⟩ := a
    · by_cases h : test v = true
      · cases b <;> simp [lampWord, h, Group.Generators.wordProd_cons, ih, (ht _).mp h, generators]
      · have hn := mt (ht _).mpr h
        cases b <;> simp [lampWord, h, Group.Generators.wordProd_cons, ih, hn, generators]
    · cases b <;> simp [lampWord, ih, Group.Generators.wordProd_cons, generators]

/-- The word tests for both factors suffice, even when the generators themselves
are not computable. -/
theorem wreathWordTest_iff (lampTest : List (ι × Bool) → Bool)
    (ha : ∀ u, lampTest u = true ↔ A.wordProd u = 1) (test : List (κ × Bool) → Bool)
    (ht : ∀ v, test v = true ↔ B.wordProd v = 1) (w : List ((ι ⊕ κ) × Bool)) :
    wreathWordTest lampTest test w = true ↔ (P).wordProd w = 1 := by
  simp only [wreathWordTest, Bool.and_eq_true, ht, List.all_eq_true, ha,
    wordProd_lampWord A B test ht, wordProd_cursorWord A B]
  constructor
  · rintro ⟨hp, hs⟩
    apply Subtype.ext
    ext q
    · by_contra h
      obtain ⟨u, v, he, hu⟩ := exists_split_of_lit A B w h
      have hm : u ∈ w.inits := (List.mem_inits _ _).mpr ⟨v, he.symm⟩
      exact h (hu ▸ hs u hm)
    · exact hp
  · intro h
    simp [h]

end Correctness

/-- The unit-step word problem is the vanishing of a signed sum. -/
def integerWordTest (w : List (Unit × Bool)) : Bool :=
  decide ((w.map fun a ↦ if a.2 then (1 : ℤ) else -1).sum = 0)

theorem integerWordTest_iff (w : List (Unit × Bool)) :
    integerWordTest w = true ↔ Int.unitStep.wordProd w = 1 := by
  have he : (Int.unitStep.wordProd w).toAdd =
      (w.map fun a ↦ if a.2 then (1 : ℤ) else -1).sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      rw [Group.Generators.wordProd_cons, toAdd_mul, ih]
      cases b <;> simp [Int.unitStep]
  rw [integerWordTest, decide_eq_true_eq, ← he]
  exact toAdd.injective.eq_iff (b := 1)

/-- Lift a cursor word test to integer lamps with unit adjustments. -/
def wordTest (test : List (κ × Bool) → Bool) (w : List ((Unit ⊕ κ) × Bool)) : Bool :=
  wreathWordTest integerWordTest test w

theorem wordTest_iff (B : Group.Generators Q κ) (test : List (κ × Bool) → Bool)
    (ht : ∀ w, test w = true ↔ B.wordProd w = 1) (w : List ((Unit ⊕ κ) × Bool)) :
    wordTest test w = true ↔ (generators Int.unitStep B).wordProd w = 1 :=
  wreathWordTest_iff Int.unitStep B integerWordTest integerWordTest_iff test ht w

end RestrictedWreath
