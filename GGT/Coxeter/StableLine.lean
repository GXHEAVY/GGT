/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableEvaluator
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# An executable speed calculation on the infinite dihedral group

**Source.** Mathlib's [dihedral groups](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean)
use parameter zero for the infinite case. We verify a Coxeter system
for this model and specialise the wall evaluator with one color.
-/

@[expose] public section

namespace CoxeterSystem.DihedralLine

open DihedralGroup

/-- Two involutions with no finite product relation. -/
def diagram : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- The two generating reflections. -/
def generator : Fin 2 → DihedralGroup 0 := ![sr 0, sr 1]

theorem liftable : diagram.IsLiftable generator := by
  unfold CoxeterMatrix.IsLiftable
  decide

def evaluate : diagram.Group →* DihedralGroup 0 :=
  diagram.toCoxeterSystem.lift ⟨generator, liftable⟩

private theorem evaluate_simple (i : Fin 2) : evaluate (diagram.simple i) = generator i :=
  diagram.toCoxeterSystem.lift_apply_simple liftable i

def exponent (n : ZMod 0) : ℤ := n

def encode : DihedralGroup 0 → diagram.Group
  | r n => (diagram.simple 0 * diagram.simple 1) ^ (exponent n)
  | sr n => diagram.simple 0 * (diagram.simple 0 * diagram.simple 1) ^ (exponent n)

theorem evaluate_encode (g : DihedralGroup 0) : evaluate (encode g) = g := by
  cases g with
  | r n =>
    rw [encode, map_zpow, map_mul, evaluate_simple, evaluate_simple]
    change (sr 0 * sr 1 : DihedralGroup 0) ^ (exponent n) = _
    rw [sr_mul_sr, sub_zero, r_one_zpow]
    rfl
  | sr n =>
    rw [encode, map_mul, map_zpow, map_mul, evaluate_simple, evaluate_simple]
    change sr 0 * (sr 0 * sr 1 : DihedralGroup 0) ^ (exponent n) = _
    rw [sr_mul_sr, sub_zero, r_one_zpow, sr_mul_r, zero_add]
    rfl

private theorem encode_step (i : Fin 2) (g : DihedralGroup 0) :
    encode (generator i * g) = diagram.simple i * encode g := by
  have hs := diagram.toCoxeterSystem.simple_mul_simple_self 0
  have hj := diagram.toCoxeterSystem.inv_simple 1
  have hi := diagram.toCoxeterSystem.inv_simple 0
  simp only [CoxeterMatrix.toCoxeterSystem_simple] at hs hi hj
  fin_cases i <;> cases g with
  | r n =>
    first
    | change encode (sr 0 * r n) = diagram.simple 0 * encode (r n)
      rw [sr_mul_r, zero_add, encode, encode]
    | change encode (sr 1 * r n) = diagram.simple 1 * encode (r n)
      rw [sr_mul_r, encode, encode]
      change diagram.simple 0 * (diagram.simple 0 * diagram.simple 1) ^ (1 + (exponent n)) = _
      rw [zpow_add, zpow_one, ← mul_assoc, ← mul_assoc, hs, one_mul]
  | sr n =>
    first
    | change encode (sr 0 * sr n) = diagram.simple 0 * encode (sr n)
      rw [sr_mul_sr, sub_zero, encode, encode, ← mul_assoc, hs, one_mul]
    | change encode (sr 1 * sr n) = diagram.simple 1 * encode (sr n)
      rw [sr_mul_sr, encode, encode]
      change (diagram.simple 0 * diagram.simple 1) ^ ((exponent n) - 1) = _
      rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_one, mul_inv_rev, hj, hi, mul_assoc]

theorem encode_evaluate (w : diagram.Group) : encode (evaluate w) = w := by
  induction w using diagram.toCoxeterSystem.simple_induction_left with
  | one =>
    rw [map_one, DihedralGroup.one_def, encode]
    exact zpow_zero _
  | mul_simple_left w i ih =>
    rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, evaluate_simple, encode_step, ih]

/-- The usual representation of the infinite dihedral Coxeter system. -/
def system : CoxeterSystem diagram (DihedralGroup 0) :=
  ⟨(show diagram.Group ≃* DihedralGroup 0 from
    { toFun := evaluate
      invFun := encode
      left_inv := encode_evaluate
      right_inv := evaluate_encode
      map_mul' := map_mul evaluate }).symm⟩

theorem simple_eq (i : Fin 2) : system.simple i = generator i := evaluate_simple i

/-- The two simple generators have no finite exponent between them, so
one color suffices. -/
theorem preserves_trivial :
    system.PreservesFiniteExponents (1 : DihedralGroup 0 →* Unit) := by
  intro i j hij
  have he : diagram i j = 1 := by
    fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (hij rfl)
  simp [he]

/-- A speed evaluator for arbitrary words over the two simple reflections. -/
def speed (l : List (Fin 2)) : ℕ :=
  speedFromWalls generator (fun _ ↦ ()) 1 l

theorem speed_eq (l : List (Fin 2)) :
    (speed l : ℝ) = system.generators.stableWordLength (system.wordProd l) := by
  have h := preserves_trivial.speedFromWalls_eq (by decide : 0 < 1) l (fun _ ↦ by simp)
  rw [funext simple_eq] at h
  exact h


end CoxeterSystem.DihedralLine
