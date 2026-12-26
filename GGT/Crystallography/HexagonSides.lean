/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.Hexagon
import Mathlib.Tactic.FinCases

/-!
# Six half-open sides of an A₂ sphere

**Source.** Baake and Grimm,
[Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=6)
gives the initial counts. We count every positive sphere by assigning each
corner to the side beginning there.
-/

@[expose] public section

namespace RootGraph

/-- Start at (n,0) and traverse each side including its first point. -/
def boundary (n : ℕ) (p : Fin 6 × Fin n) : Plane :=
  let r : ℤ := n
  let t : ℤ := p.2.val
  ![point r t, point (r - t) r, point (-t) (r - t),
    point (-r) (-t), point (t - r) (-r), point t (t - r)] p.1

theorem boundary_injective (n : ℕ) : Function.Injective (boundary n) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have ht := t.isLt
  have hu := u.isLt
  fin_cases i <;> fin_cases j <;>
    simp [boundary, point_inj, Fin.ext_iff] at h ⊢ <;> omega

private theorem on_boundary (n : ℕ) (p : Fin 6 × Fin n) :
    a2.wordLength (boundary n p) = n := by
  obtain ⟨i, t⟩ := p
  have ht := t.isLt
  fin_cases i <;> simp [boundary, a2_length] <;> omega

theorem a2_sphere_eq_range {n : ℕ} (hn : 0 < n) :
    a2.wordSphere n = Set.range (boundary n) := by
  ext p
  constructor
  · obtain ⟨⟨x,y⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    change a2.wordLength (point x y) = n → point x y ∈ Set.range (boundary n)
    rw [a2_length]
    intro h
    by_cases he : x = n ∧ 0 ≤ y ∧ y < n
    · refine ⟨(0, ⟨y.toNat, by omega⟩), ?_⟩
      simp [boundary, point_inj]; omega
    by_cases hnorth : y = n ∧ 0 < x ∧ x ≤ n
    · refine ⟨(1, ⟨((n : ℤ) - x).toNat, by omega⟩), ?_⟩
      simp [boundary, point_inj]; omega
    by_cases hnw : y - x = n ∧ x ≤ 0 ∧ 0 < y
    · refine ⟨(2, ⟨(-x).toNat, by omega⟩), ?_⟩
      simp [boundary, point_inj]; omega
    by_cases hw : x = -(n : ℤ) ∧ y ≤ 0 ∧ -(n : ℤ) < y
    · refine ⟨(3, ⟨(-y).toNat, by omega⟩), ?_⟩
      simp [boundary, point_inj]; omega
    by_cases hs : y = -(n : ℤ) ∧ -(n : ℤ) ≤ x ∧ x < 0
    · refine ⟨(4, ⟨(x + n).toNat, by omega⟩), ?_⟩
      simp [boundary, point_inj]; omega
    refine ⟨(5, ⟨x.toNat, by omega⟩), ?_⟩
    simp [boundary, point_inj]; omega
  · rintro ⟨q, rfl⟩
    exact on_boundary n q

/-- Each of the six sides contributes exactly n points. -/
theorem a2_sphere_ncard {n : ℕ} (hn : 0 < n) :
    (a2.wordSphere n).ncard = 6 * n := by
  rw [a2_sphere_eq_range hn, Set.ncard_range_of_injective (boundary_injective n),
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

end RootGraph
