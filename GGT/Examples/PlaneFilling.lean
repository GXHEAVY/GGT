/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Commutator
public import GGT.Metric.Prod
public import GGT.Growth.Integers
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Filling loops in the square lattice

**Source.** Riley, *What is a Dehn function?*,
[Proposition 2.11 and Exercise 2.12](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7).
Use one commutator relator. We compare the costs of collecting horizontal
letters relative to the lowest and highest vertical levels.
-/

@[expose] public section

namespace SquareLattice

open Group FreeGroup
open scoped commutatorElement

abbrev Plane := Multiplicative ℤ × Multiplicative ℤ
abbrev Axis := Unit ⊕ Unit
abbrev Word := List (Axis × Bool)

def axes : Generators Plane Axis := Int.unitStep.prod Int.unitStep

def a : FreeGroup Axis := of (.inl ())
def b : FreeGroup Axis := of (.inr ())

/-- Riley uses the cyclic conjugate a⁻¹ b⁻¹ a b. -/
def relations : Set (FreeGroup Axis) := {⁅a, b⁆}

private def sign (s : Bool) : ℤ := if s then 1 else -1

/-- Horizontal and vertical displacement. -/
def horizontal (w : Word) : ℤ := (axes.wordProd w).1.toAdd
def vertical (w : Word) : ℤ := (axes.wordProd w).2.toAdd

private theorem move_right (s : Bool) (w : Word) :
    horizontal ((.inl (), s) :: w) = sign s + horizontal w ∧
    vertical ((.inl (), s) :: w) = vertical w ∧
    mk ((.inl (), s) :: w) = a ^ sign s * mk w := by
  unfold horizontal vertical
  rw [Generators.wordProd_cons]
  cases s <;> simp [sign, axes, Generators.prod, Int.unitStep, a] <;> rfl

private theorem move_up (s : Bool) (w : Word) :
    horizontal ((.inr (), s) :: w) = horizontal w ∧
    vertical ((.inr (), s) :: w) = sign s + vertical w ∧
    mk ((.inr (), s) :: w) = b ^ sign s * mk w := by
  unfold horizontal vertical
  rw [Generators.wordProd_cons]
  cases s <;> simp [sign, axes, Generators.prod, Int.unitStep, b] <;> rfl

/-- Count horizontal steps, in either direction. -/
def horizontalSteps : Word → ℕ
  | [] => 0
  | (.inl _, _) :: w => horizontalSteps w + 1
  | (.inr _, _) :: w => horizontalSteps w

/-- The cost of moving the horizontal letters past vertical powers, with
height measured relative to level k. Read the word from right to left. -/
def cost (k : ℤ) : Word → ℕ
  | [] => 0
  | (.inl _, _) :: w => cost k w + (vertical w - k).natAbs
  | (.inr _, _) :: w => cost k w

private theorem collect (k : ℤ) (w : Word) :
    HasAreaLE relations (mk w * b ^ (-k) * (b ^ (vertical w - k) * a ^ horizontal w)⁻¹)
      (cost k w) := by
  induction w with
  | nil =>
    change HasAreaLE relations (1 * b ^ (-k) * (b ^ (0 - k) * a ^ (0 : ℤ))⁻¹) 0
    simpa using HasAreaLE.one relations
  | cons l w ih =>
    rcases l with ⟨(_ | _), s⟩
    · obtain ⟨hx, hy, hw⟩ := move_right s w
      have ha : HasAreaLE relations ⁅a, b⁆ 1 := .relator rfl
      have he := ha.rectangle (sign s) (vertical w - k)
      have hs : (sign s).natAbs = 1 := by cases s <;> decide
      rw [hs, one_mul, mul_one, commutatorElement_def] at he
      rw [hw, hx, hy, zpow_add, cost]
      convert (ih.conj (a ^ sign s)).mul he using 1
      group
    · obtain ⟨hx, hy, hw⟩ := move_up s w
      rw [hw, hx, hy, add_sub_assoc, zpow_add, cost]
      convert ih.conj (b ^ sign s) using 1
      group

/-- A closed path crosses its entire vertical range at least twice.
For open paths we allow the absolute vertical displacement as an error.
For any enclosing levels the two costs sum to their separation times
the number of horizontal steps. -/
private theorem levels (w : Word) :
    ∃ lo hi : ℤ, lo ≤ 0 ∧ 0 ≤ hi ∧ lo ≤ vertical w ∧ vertical w ≤ hi ∧
      2 * (hi - lo) + horizontalSteps w ≤ (w.length : ℤ) + (vertical w).natAbs ∧
      ∀ l u : ℤ, l ≤ lo → hi ≤ u →
        cost l w + cost u w = horizontalSteps w * (u - l).natAbs := by
  induction w with
  | nil =>
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    simp [vertical, horizontalSteps, cost]
  | cons p w ih =>
    obtain ⟨lo, hi, hlo, hhi, hl, hu, hn, hc⟩ := ih
    rcases p with ⟨(_ | _), s⟩
    · have hy := (move_right s w).2.1
      rw [hy, horizontalSteps, List.length_cons]
      refine ⟨lo, hi, hlo, hhi, hl, hu, by omega, ?_⟩
      intro l u h₁ h₂
      rw [cost, cost, Nat.succ_mul]
      have := hc l u h₁ h₂
      omega
    · have hy := (move_up s w).2.1
      rw [hy, horizontalSteps, List.length_cons]
      let y := sign s + vertical w
      refine ⟨min lo y, max hi y, (min_le_left _ _).trans hlo, hhi.trans (le_max_left _ _),
        min_le_right _ _, le_max_right _ _, ?_, ?_⟩
      · unfold y
        have : sign s = 1 ∨ sign s = -1 := by cases s <;> decide
        omega
      · intro l u h₁ h₂
        exact hc l u (h₁.trans (min_le_left _ _)) ((le_max_left _ _).trans h₂)

/-- Riley's sharp quadratic upper bound. We avoid division by returning
an actual number of conjugates whose product with 16 is at most n². -/
theorem area_le (w : Word) (hw : axes.wordProd w = 1) :
    ∃ m, HasAreaLE relations (mk w) m ∧ 16 * m ≤ w.length ^ 2 := by
  have hx : horizontal w = 0 := by simp [horizontal, hw]
  have hy : vertical w = 0 := by simp [vertical, hw]
  have hf (k : ℤ) : HasAreaLE relations (mk w) (cost k w) := by
    simpa [hx, hy] using collect k w
  obtain ⟨lo, hi, hlo, hhi, _, _, hn, hc⟩ := levels w
  rw [hy] at hn
  have hv : 2 * (hi - lo).natAbs + horizontalSteps w ≤ w.length := by omega
  have he := hc lo hi le_rfl le_rfl
  have hsum : 8 * (cost lo w + cost hi w) ≤ w.length ^ 2 := by
    rw [he]
    have hh := Nat.mul_le_mul hv hv
    zify at hh ⊢
    nlinarith only [hh, sq_nonneg ((horizontalSteps w : ℤ) - 2 * |hi - lo|)]
  rcases le_total (cost lo w) (cost hi w) with h | h
  · exact ⟨_, hf lo, by omega⟩
  · exact ⟨_, hf hi, by omega⟩

/-- Every null word in the two coordinate steps has even length. -/
theorem even_length_of_null (w : Word) (hw : axes.wordProd w = 1) : Even w.length := by
  have aux (v : Word) : ∃ m : ℤ, (v.length : ℤ) = horizontal v + vertical v + 2 * m := by
    induction v with
    | nil => exact ⟨0, by simp [horizontal, vertical]⟩
    | cons p v ih =>
      obtain ⟨m, hm⟩ := ih
      rcases p with ⟨(_ | _), s⟩
      · obtain ⟨hx, hy, _⟩ := move_right s v
        rw [hx, hy, List.length_cons]
        cases s
        · exact ⟨m + 1, by simp [sign]; omega⟩
        · exact ⟨m, by simp [sign]; omega⟩
      · obtain ⟨hx, hy, _⟩ := move_up s v
        rw [hx, hy, List.length_cons]
        cases s
        · exact ⟨m + 1, by simp [sign]; omega⟩
        · exact ⟨m, by simp [sign]; omega⟩
  obtain ⟨m, hm⟩ := aux w
  simp [horizontal, vertical, hw] at hm
  exact ⟨m.toNat, by omega⟩

/-- The commutator normally generates the kernel of the two coordinate steps. -/
theorem ker_axes : axes.lift.ker = Subgroup.normalClosure relations := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, rfl⟩ := (show Function.Surjective (@mk Axis) from Quot.mk_surjective) x
    obtain ⟨_, he, _⟩ := area_le w (MonoidHom.mem_ker.mp hx)
    exact he.mem_normalClosure
  · apply Subgroup.normalClosure_le_normal
    rintro x (hx : x = ⁅a, b⁆)
    rw [hx]
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The standard one-relator presentation of the integer plane. -/
def presentation : Presentation Plane Axis where
  toGenerators := axes
  rel := relations
  lift_ker_eq_normalClosure := ker_axes

end SquareLattice
