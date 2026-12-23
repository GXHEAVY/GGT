/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampLength
public import GGT.Metric.DeadEnd

/-!
# Exact escape distance for a fully lit interval

**Sources.** Cleary and Taback,
[Theorem 4.3](https://arxiv.org/pdf/math/0309344#page=10)
and Riley, [p. 36](https://pi.math.cornell.edu/~riley/Teaching/Solvable_groups/The_Geometry_of_Solvable_Groups-Amin_Saied.pdf#page=39).
We compute the minimum distance to the exterior of the closed ball for
the two-state example, including the final step.
-/

@[expose] public section

namespace Lamplighter

open Multiplicative

/-- Start at zero with precisely the sites in s lit. -/
def atOrigin (s : Finset ℤ) : L :=
  ⟨⟨fun q ↦ if q.toAdd ∈ s then ofAdd 1 else 1, 1⟩, by
    apply (s.finite_toSet.preimage (toAdd (α := ℤ)).injective.injOn).subset
    intro q
    change (if q.toAdd ∈ s then (ofAdd 1 : Lamp) else 1) ≠ 1 → q.toAdd ∈ s
    split <;> simp_all⟩

@[simp] theorem cursor_atOrigin (s : Finset ℤ) : cursor (atOrigin s) = 0 := rfl

@[simp] theorem lit_atOrigin (s : Finset ℤ) : lit (atOrigin s) = s := by
  ext i
  simp [atOrigin, show (ofAdd 1 : Lamp) ≠ 1 by decide]

@[simp] theorem cursor_atOrigin_mul (s : Finset ℤ) (x : L) :
    cursor (atOrigin s * x) = cursor x := by
  simp [atOrigin, cursor]

theorem lit_atOrigin_mul_subset (s : Finset ℤ) (x : L) :
    lit (atOrigin s * x) ⊆ s ∪ lit x := by
  intro i hi
  rw [Finset.mem_union]
  by_cases h : i ∈ s
  · exact Or.inl h
  right
  simpa [atOrigin, h] using hi

/-- All lamps at distance at most n from the origin are on. -/
def full (n : ℕ) : L := atOrigin (Finset.Icc (-(n : ℤ)) n)

@[simp] theorem cursor_full (n : ℕ) : cursor (full n) = 0 := rfl

@[simp] theorem lit_full (n : ℕ) : lit (full n) = Finset.Icc (-(n : ℤ)) n :=
  lit_atOrigin _

theorem card_lit_full (n : ℕ) : (lit (full n)).card = 2 * n + 1 := by
  rw [lit_full, Int.card_Icc]
  omega

theorem length_full (n : ℕ) : generators.wordLength (full n) = 6 * n + 1 := by
  have h := length_eq_of_extremes (full n) (-(n : ℤ)) n
    (by simp [required]) (by simp [required]) (by
      intro i hi
      simp only [required, Finset.mem_insert, cursor_full, lit_full, Finset.mem_Icc] at hi
      omega)
  rw [card_lit_full, cursor_full, abs_zero] at h
  omega

theorem length_escape (n : ℕ) :
    generators.wordLength (shift (full n) (2 * n + 1)) = 6 * n + 2 := by
  let p : ℤ := 2 * n + 1
  have h := length_eq_of_extremes (shift (full n) p) (-(n : ℤ)) p
    (by simp [required]) (by simp [required]) (by
      intro i hi
      simp only [required, Finset.mem_insert, cursor_shift, cursor_full, lit_shift,
        lit_full, Finset.mem_Icc] at hi
      unfold p at *
      omega)
  rw [lit_shift, card_lit_full, cursor_shift, cursor_full, zero_add, abs_of_nonneg
    (show 0 ≤ p by unfold p; omega)] at h
  change generators.wordLength (shift (full n) p) = _
  unfold p at *
  omega

/-- Even allowing a mix of switches and moves, no path of at most 2n
steps from this configuration leaves the original closed ball. -/
theorem length_mul_full_le (n : ℕ) (x : L) (hx : generators.wordLength x ≤ 2 * n) :
    generators.wordLength (full n * x) ≤ generators.wordLength (full n) := by
  obtain ⟨a, b, ha, hb, hl, hr, hs, he⟩ := exists_extremes x
  have hp : cursor (full n * x) = cursor x := cursor_atOrigin_mul _ x
  have hu : lit (full n * x) ⊆ lit (full n) ∪ lit x := by
    rw [lit_full]
    exact lit_atOrigin_mul_subset _ _
  have hbound (i : ℤ) (hi : i ∈ required (lit (full n * x)) (cursor (full n * x))) :
      min (-(n : ℤ)) a ≤ i ∧ i ≤ max (n : ℤ) b := by
    simp only [required, Finset.mem_insert, hp] at hi
    rcases hi with rfl | rfl | hi
    · omega
    · omega
    rcases Finset.mem_union.mp (hu hi) with ht | ht
    · rw [lit_full, Finset.mem_Icc] at ht
      omega
    · have := hs i ht
      omega
  have h := length_le_of_bounds _ _ _ hbound
  rw [hp] at h
  rw [length_full]
  have hab := abs_nonneg (cursor x)
  by_cases hw : b - a ≤ (n : ℤ)
  · have sub : lit (full n * x) ⊆ lit (full n) := by
      intro i hi
      rcases Finset.mem_union.mp (hu hi) with ht | ht
      · exact ht
      rw [lit_full, Finset.mem_Icc]
      have := hs i ht
      omega
    have hc := Finset.card_le_card sub
    rw [card_lit_full] at hc
    omega
  · have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    rw [card_lit_full] at hc
    omega

theorem escapeDepth_full (n : ℕ) : generators.HasEscapeDepth (full n) (2 * n + 1) := by
  refine ⟨fun x hx ↦ length_mul_full_le n x (by omega), ?_⟩
  let k : ℤ := 2 * n + 1
  let x := shift 1 k
  have he : generators.wordLength (full n) < generators.wordLength (full n * x) := by
    have hx : full n * x = shift (full n) k := by simp [shift, x]
    rw [hx, length_full, length_escape]
    omega
  refine ⟨x, ?_, he⟩
  have hl : ¬generators.wordLength x ≤ 2 * n := fun h ↦ he.not_ge (length_mul_full_le n x h)
  have hu := length_shift 1 k
  rw [Group.Generators.wordLength_one] at hu
  unfold x k at *
  omega

theorem deadEnd_full {n : ℕ} (hn : 0 < n) : generators.IsDeadEnd (full n) :=
  (escapeDepth_full n).isDeadEnd (by omega)

theorem unbounded_depth (N : ℕ) :
    ∃ (x : L) (k : ℕ), generators.IsDeadEnd x ∧ generators.HasEscapeDepth x k ∧ N < k :=
  ⟨_, _, deadEnd_full (Nat.succ_pos N), escapeDepth_full _, by omega⟩

end Lamplighter
