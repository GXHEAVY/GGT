/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallParity

/-!
# Right-angled Coxeter systems and standard retractions

**Sources.** [Constantinescu, Kahle and Varbaro, p. 6](https://arxiv.org/pdf/1705.01802#page=6)
give the matrix convention. [Ferov, §3, p. 9](https://arxiv.org/pdf/1409.8594#page=9)
uses retractions onto full subgroups in graph products. Here each vertex
group has order two and we allow an arbitrary index type.
-/

@[expose] public section

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Distinct simple generators either commute or have no defining braid relation. -/
def CoxeterMatrix.IsRightAngled (M : CoxeterMatrix B) : Prop :=
  ∀ i j, i ≠ j → M i j = 0 ∨ M i j = 2

namespace CoxeterSystem

variable (cs : CoxeterSystem M W)

theorem commute_of_two {i j : B} (h : M i j = 2) : Commute (cs.simple i) (cs.simple j) := by
  have he := cs.simple_mul_simple_pow i j
  rw [h, pow_two] at he
  simpa [Commute, SemiconjBy] using (eq_inv_of_mul_eq_one_left he)

theorem liftable_of_rightAngled {T : Type*} [Monoid T] (hr : M.IsRightAngled) (f : B → T)
    (hi : ∀ i, f i * f i = 1) (hc : ∀ i j, M i j = 2 → Commute (f i) (f j)) :
    M.IsLiftable f := by
  intro i j
  by_cases h : i = j
  · simp [h, hi]
  rcases hr i j h with hm | hm
  · rw [hm, pow_zero]
  · rw [hm, (hc i j hm).mul_pow, pow_two, pow_two, hi, hi, one_mul]

variable (hr : M.IsRightAngled) (p : B → Bool)

/-- Erase the letters outside the chosen subalphabet. -/
def retractLetters : W →* W :=
  cs.lift ⟨fun i ↦ if p i then cs.simple i else 1,
    liftable_of_rightAngled hr _ (fun i ↦ by split <;> simp) (by
      intro i j h
      split <;> split
      · exact cs.commute_of_two h
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _)⟩

@[simp] theorem retractLetters_simple (i : B) :
    cs.retractLetters hr p (cs.simple i) = if p i then cs.simple i else 1 :=
  cs.lift_apply_simple _ i

theorem retractLetters_wordProd (l : List B) :
    cs.retractLetters hr p (cs.wordProd l) = cs.wordProd (l.filter p) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases h : p i <;> simp [wordProd_cons, ih, h]

/-- In a reduced expression, membership in the retract is visible letter by letter. -/
theorem retractLetters_fixed_iff {l : List B} (hl : cs.IsReduced l) :
    cs.retractLetters hr p (cs.wordProd l) = cs.wordProd l ↔ ∀ i ∈ l, p i = true := by
  rw [cs.retractLetters_wordProd]
  constructor
  · intro he
    have h := cs.length_wordProd_le (l.filter p)
    rw [he, hl.eq] at h
    have h' := (List.filter_sublist (p := p) (l := l)).eq_of_length_le h
    exact List.filter_eq_self.mp h'
  · intro h
    rw [List.filter_eq_self.mpr h]

end CoxeterSystem
