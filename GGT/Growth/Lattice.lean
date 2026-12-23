/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Polynomial
public import Mathlib.Algebra.Group.Action.TypeTags

/-!
# Growth of the integer lattice

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.1.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
asks for the degree of growth of the free abelian group of rank `d`.
We take all simultaneous unit steps (including the zero step) so that the balls
are cubes. This gives an exact count before changing generators.
-/

@[expose] public section

open Multiplicative Set

namespace IntLattice

/-- The free abelian group of rank `d`, written multiplicatively for the word metric. -/
abbrev Lattice (d : ℕ) := Multiplicative (Fin d → ℤ)

/-- A step changes each coordinate independently by at most one. -/
abbrev Step (d : ℕ) := Fin d → Icc (-1 : ℤ) 1

variable {d : ℕ}

def step (s : Step d) : Lattice d := ofAdd fun i ↦ (s i).val

/-- Remove one simultaneous step towards zero. This induction proves both generation
and the sharp bound on the number of steps. -/
private theorem cube_induction {p : ℕ → Lattice d → Prop}
    (zero : p 0 1) (succ : ∀ n x s, p n x → p (n + 1) (step s * x))
    (r : ℕ) (g : Lattice d) (hg : ∀ i, -(r : ℤ) ≤ g.toAdd i ∧ g.toAdd i ≤ r) :
    p r g := by
  induction r generalizing g with
  | zero =>
    have he : g = 1 := by
      apply toAdd.injective
      funext i
      change g.toAdd i = 0
      have := hg i
      omega
    exact he.symm ▸ zero
  | succ r ih =>
    let s : Step d := fun i ↦ ⟨max (-1) (min 1 (g.toAdd i)), by
      rw [mem_Icc]
      omega⟩
    have h := succ r ((step s)⁻¹ * g) s (ih _ (by
      intro i
      change -(r : ℤ) ≤ -(s i).val + g.toAdd i ∧ -(s i).val + g.toAdd i ≤ r
      dsimp [s]
      have := hg i
      omega))
    simpa using h

/-- The generating family consisting of all simultaneous unit steps. -/
def cube (d : ℕ) : Group.Generators (Lattice d) (Step d) where
  val := step
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨r, hr⟩ := (finite_range fun i ↦ (g.toAdd i).natAbs).bddAbove
    apply cube_induction (p := fun _ x ↦ x ∈ Subgroup.closure (range (@step d)))
      (Subgroup.one_mem _) (fun _ _ s h ↦ Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨s, rfl⟩) h) r g
    intro i
    have hi : (g.toAdd i).natAbs ≤ r := hr (mem_range_self i)
    omega

theorem cube_wordLength_le_iff (g : Lattice d) (r : ℕ) :
    (cube d).wordLength g ≤ r ↔ ∀ i, -(r : ℤ) ≤ g.toAdd i ∧ g.toAdd i ≤ r := by
  constructor
  · rw [Group.Generators.wordLength_le_iff]
    rintro ⟨w, hw, rfl⟩ i
    induction w generalizing r with
    | nil =>
      rw [Group.Generators.wordProd_nil]
      change -(r : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ r
      omega
    | cons a w ih =>
      obtain ⟨s, b⟩ := a
      rw [List.length_cons] at hw
      have := ih w.length le_rfl
      have hs := mem_Icc.mp (s i).property
      rw [Group.Generators.wordProd_cons]
      let z := ((cube d).wordProd w).toAdd i
      cases b
      · change -(r : ℤ) ≤ -(s i).val + z ∧ -(s i).val + z ≤ r
        omega
      · change -(r : ℤ) ≤ (s i).val + z ∧ (s i).val + z ≤ r
        omega
  · apply cube_induction (p := fun n x ↦ (cube d).wordLength x ≤ n) (by simp) _ r g
    intro n x s hx
    have hs : (cube d).wordLength (step s) ≤ 1 := by
      simpa [cube] using (cube d).wordLength_wordProd_le [(s, true)]
    rw [Nat.add_comm]
    exact ((cube d).wordLength_mul_le _ _).trans (Nat.add_le_add hs hx)

/-- Counting the cube, including rank zero and radius zero. -/
theorem cube_wordGrowth (d r : ℕ) : (cube d).wordGrowth r = (2 * r + 1) ^ d := by
  let e : {g : Lattice d | (cube d).wordLength g ≤ r} ≃ (Fin d → Icc (-(r : ℤ)) r) :=
    { toFun := fun g i ↦ ⟨g.val.toAdd i, (cube_wordLength_le_iff _ _).mp g.property i⟩
      invFun := fun x ↦ ⟨ofAdd fun i ↦ (x i).val,
        (cube_wordLength_le_iff _ _).mpr fun i ↦ (x i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Group.Generators.wordGrowth, ← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq, ← Finset.coe_Icc, ncard_coe_finset,
    Int.card_Icc]
  congr 1
  omega

theorem cube_polynomialGrowth (d : ℕ) : HasPolynomialGrowthOfDegree (cube d).wordGrowth d := by
  refine ⟨1, 3 ^ d, Nat.one_pos, by positivity, fun r hr ↦ ?_⟩
  rw [cube_wordGrowth, one_mul, ← mul_pow]
  exact ⟨Nat.pow_le_pow_left (by omega) _, Nat.pow_le_pow_left (by omega) _⟩

end IntLattice
