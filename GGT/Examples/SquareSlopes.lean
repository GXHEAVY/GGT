/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.IntegerSlopes
public import GGT.Examples.WallpaperP4
public import GGT.GroupAction.SchreierMetric
import Mathlib.Tactic.FinCases

/-!
# Four directions on the square lattice

**Sources.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4),
recalls the torus slope construction. Huang,
[Case 2.6.1](https://digicoll.lib.berkeley.edu/record/313094/files/2025Spring_Huang_Siqi.pdf#page=34),
describes p4. We compare three distances on the orbit of the origin.
-/

@[expose] public section

open SimpleGraph IntegerSlopes Multiplicative

namespace WallpaperP4

abbrev Square := Fin 2 → ℤ

def forms (i : Fin 4) : Square →+ ℤ where
  toFun x := ![x 0, x 1, x 0 + x 1, x 0 - x 1] i
  map_zero' := by fin_cases i <;> simp
  map_add' x y := by fin_cases i <;> simp <;> omega

theorem four_pairs : IndependentPairs forms := by
  constructor
  · intro i k
    fin_cases i
    · exact ⟨![k, 0], rfl⟩
    · exact ⟨![0, k], rfl⟩
    · exact ⟨![k, 0], by simp [forms]⟩
    · exact ⟨![k, 0], by simp [forms]⟩
  · intro i j hij
    let u : Fin 4 → Square := ![![0, 1], ![1, 0], ![1, -1], ![1, 1]]
    have h : forms i (u i) = 0 := by fin_cases i <;> decide +kernel
    have ht : forms j (u i) ≠ 0 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel
    rcases lt_or_gt_of_ne ht with hn | hp
    · exact ⟨-u i, by simp [h], by simp [hn]⟩
    · exact ⟨u i, h, hp⟩

theorem missing_values (x : Square) :
    ¬ (forms 2 x = 0 ∧ forms 3 x = 1) := by
  simp [forms]
  omega

theorem coords_turn (x : Plane) :
    let y := coords forms x.toAdd
    coords forms (quarterTurn x).toAdd = ![-y 1, y 0, y 3, -y 2] := by
  funext i
  fin_cases i <;> simp [forms, coords, quarterTurn] <;> omega

noncomputable def fourIso (o : Square) :
    WallDual.graph (axisWalls ∘ coords forms) o ≃g IntegerGrid.graph (Fin 4) :=
  dualIso forms four_pairs o

theorem distance_bounds (x y : Square) :
    let d := taxi x y
    let w := taxi (coords forms x) (coords forms y)
    2 * d ≤ w ∧ w ≤ 3 * d := by
  simp only [taxi, Fin.sum_univ_succ, coords, forms]
  simp
  omega

theorem turn_distances (n : ℕ) (hn : 0 < n) :
    let x : Square := ![n, 0]
    let y : Square := ![0, n]
    (generators.simpleSchreier Plane).dist (ofAdd x) (ofAdd y) = 1 ∧
      (IntegerGrid.graph (Fin 2)).dist x y = 2 * n ∧
      (WallDual.graph (axisWalls ∘ coords forms) x).dist
        (point forms x x) (point forms x y) = 4 * n := by
  intro x y
  refine ⟨dist_eq_one_iff_adj.mpr ?_, ?_, ?_⟩
  · rw [Group.Generators.simpleSchreier, fromRel_adj]
    refine ⟨?_, Or.inl ⟨2, ?_⟩⟩
    · intro he
      have h := congrFun (congrArg toAdd he) 0
      simp [x, y] at h
      omega
    · change (1 : Plane) * (quarterTurn ^ (1 : ZMod 4).val) (ofAdd x) = ofAdd y
      rw [one_mul, ZMod.val_one_eq_one_mod, show 1 % 4 = 1 from rfl, pow_one]
      apply toAdd.injective
      funext i
      fin_cases i <;> simp [x, y, quarterTurn]
  · rw [(IntegerGrid.steps _).dist]
    simp [taxi, Fin.sum_univ_succ, x, y]
    omega
  · rw [dist_point forms four_pairs]
    simp [taxi, Fin.sum_univ_succ, coords, forms, x, y]
    omega

end WallpaperP4
