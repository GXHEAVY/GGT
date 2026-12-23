/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Geometry.Group.WordMetric

/-!
# Comparing word lengths

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.2.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101).
We prove the length estimate for homomorphisms, then apply it to the identity in
both directions. The word metric between `x` and `y` uses the length of `x⁻¹ * y`.
-/

@[expose] public section

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

/-- A bound on the images of generators gives a linear bound on every image. -/
@[to_additive]
theorem wordLength_map_le (Q : Generators H κ) (f : G →* H) {C : ℕ}
    (h : ∀ i, Q.wordLength (f (P.val i)) ≤ C) (g : G) :
    Q.wordLength (f g) ≤ C * P.wordLength g := by
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [wordProd_cons, map_mul, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply (Q.wordLength_mul_le _ _).trans
    refine Nat.add_le_add ?_ ih
    cases b <;> simpa [wordLength_inv] using h i

/-- Finiteness is only needed on the source side of the comparison. -/
@[to_additive]
theorem exists_wordLength_map_le [Finite ι] (Q : Generators H κ) (f : G →* H) :
    ∃ C : ℕ, 0 < C ∧ ∀ g, Q.wordLength (f g) ≤ C * P.wordLength g := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i ↦ Q.wordLength (f (P.val i)))).bddAbove
  exact ⟨C + 1, Nat.succ_pos _, P.wordLength_map_le Q f
    (fun i ↦ Nat.le_succ_of_le (hC (Set.mem_range_self i)))⟩

/-- A single positive constant compares the word lengths in both directions. -/
@[to_additive]
theorem exists_wordLength_comparison [Finite ι] [Finite κ] (Q : Generators G κ) :
    ∃ C : ℕ, 0 < C ∧ ∀ g, Q.wordLength g ≤ C * P.wordLength g ∧
      P.wordLength g ≤ C * Q.wordLength g := by
  obtain ⟨a, ha, h⟩ := P.exists_wordLength_map_le Q (MonoidHom.id G)
  obtain ⟨b, _, k⟩ := Q.exists_wordLength_map_le P (MonoidHom.id G)
  exact ⟨max a b, ha.trans_le (le_max_left _ _), fun g ↦
    ⟨(h g).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      (k g).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩⟩

end Group.Generators
