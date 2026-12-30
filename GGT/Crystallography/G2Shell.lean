/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.G2Length
public import GGT.Crystallography.HexagonSides
import Mathlib.Tactic.FinCases

/-!
# Counting every G₂ shell

**Source.** [Baake and Grimm, p. 5 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=5)
give the first shell and the count from radius two onwards. We filter
three A₂ layers by a congruence and enumerate their surviving sites.
-/

@[expose] public section

namespace RootGraph

open Multiplicative

/-- In these coordinates the long steps are three times the A₂ steps. -/
def scaled (p : Plane) : Plane :=
  point (p.toAdd.1 + p.toAdd.2) (2 * p.toAdd.2 - p.toAdd.1)

theorem scaled_point (x y : ℤ) : scaled (point x y) = point (x + y) (2 * y - x) := rfl

theorem scaled_injective : Function.Injective scaled := by
  intro p q
  obtain ⟨⟨x, y⟩, rfl⟩ := ofAdd.surjective p
  obtain ⟨⟨u, v⟩, rfl⟩ := ofAdd.surjective q
  change scaled (point x y) = scaled (point u v) → point x y = point u v
  rw [scaled_point, scaled_point, point_inj, point_inj]
  omega

theorem mem_range_scaled (u v : ℤ) :
    point u v ∈ Set.range scaled ↔ (u + v) % 3 = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := ofAdd.surjective p
    change scaled (point x y) = point u v at hp
    rw [scaled_point, point_inj] at hp
    omega
  · intro h
    refine ⟨point ((2 * u - v) / 3) ((u + v) / 3), ?_⟩
    rw [scaled_point, point_inj]
    omega

theorem boundary_mem_range_scaled (m : ℕ) (i : Fin 6) (j : Fin m) :
    boundary m (i, j) ∈ Set.range scaled ↔ (m + j.val) % 3 = 0 := by
  fin_cases i <;> simp [boundary, -Set.mem_range, mem_range_scaled] <;> omega

private theorem boundary_length {m : ℕ} (i : Fin 6) (j : Fin m) :
    a2.wordLength (boundary m (i, j)) = m := by
  change boundary m (i, j) ∈ a2.wordSphere m
  rw [a2_sphere_eq_range (Nat.zero_lt_of_lt j.isLt)]
  exact Set.mem_range_self _

/-- At offset j only one of the three layers satisfies the congruence. -/
def scaledShell (n : ℕ) (p : Fin 6 × Fin (3 * n - 1)) : Plane :=
  boundary (3 * n - p.2.val % 3) (p.1, ⟨p.2.val, by omega⟩)

private theorem boundary_unique {m k : ℕ} {i l : Fin 6} {j : Fin m} {t : Fin k}
    (he : boundary m (i, j) = boundary k (l, t)) : i = l ∧ j.val = t.val := by
  have hm : m = k := by
    rw [← boundary_length i j, he, boundary_length]
  subst k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (boundary_injective _ he)
  exact ⟨rfl, rfl⟩

theorem scaledShell_injective (n : ℕ) : Function.Injective (scaledShell n) := by
  rintro ⟨i, j⟩ ⟨l, t⟩ he
  have h := boundary_unique he
  exact Prod.ext h.1 (Fin.ext h.2)

theorem scaled_length (p : Plane) :
    g2.wordLength p = (a2.wordLength (scaled p) + 2) / 3 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := ofAdd.surjective p
  exact g2_length x y

theorem scaled_sphere {n : ℕ} (hn : 0 < n) :
    scaled '' g2.wordSphere n = Set.range (scaledShell n) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change g2.wordLength p = n at hp
    rw [scaled_length] at hp
    generalize hm : a2.wordLength (scaled p) = m at hp
    have h : scaled p ∈ a2.wordSphere m := hm
    rw [a2_sphere_eq_range (by omega)] at h
    obtain ⟨⟨i, j⟩, he⟩ := h
    have hj := (boundary_mem_range_scaled m i j).mp (he.symm ▸ Set.mem_range_self p)
    have em : 3 * n - j.val % 3 = m := by omega
    refine ⟨(i, ⟨j.val, by omega⟩), ?_⟩
    obtain ⟨t, ht⟩ := j
    change 3 * n - t % 3 = m at em
    clear hm
    subst m
    exact he
  · rintro ⟨⟨i, j⟩, rfl⟩
    have hr : scaledShell n (i, j) ∈ Set.range scaled := by
      unfold scaledShell
      rw [boundary_mem_range_scaled]
      simp only
      omega
    obtain ⟨p, hp⟩ := hr
    refine ⟨p, ?_, hp⟩
    change g2.wordLength p = n
    rw [scaled_length, hp, scaledShell, boundary_length]
    simp only
    omega

theorem g2_sphere_ncard {n : ℕ} (hn : 0 < n) :
    (g2.wordSphere n).ncard = 18 * n - 6 := by
  rw [← Set.ncard_image_of_injective _ scaled_injective, scaled_sphere hn,
    Set.ncard_range_of_injective (scaledShell_injective n), Nat.card_prod, Nat.card_fin,
    Nat.card_fin]
  omega

/-- At radius one the A₂ sphere of radius zero would add an extra point. -/
theorem g2_sphere_comparison {n : ℕ} (hn : 2 ≤ n) :
    (g2.wordSphere n).ncard = 2 * (a2.wordSphere n).ncard + (a2.wordSphere (n - 1)).ncard := by
  rw [g2_sphere_ncard (by omega), a2_sphere_ncard (by omega), a2_sphere_ncard (by omega)]
  omega

end RootGraph
