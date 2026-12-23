/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Geometry.Group.WordMetric
import Mathlib.Tactic.Ring

/-!
# The integral Heisenberg group

**Source.** Sébastien Blachère, *Word distance on the discrete Heisenberg group*,
[p. 21](https://www.impan.pl/shop/en/publication/transaction/download/product/87092#page=1).
The coordinates x, y and z are the entries in positions (1,2), (2,3) and (1,3).
-/

@[expose] public section

/-- Upper unitriangular three-by-three integer matrices in coordinates. -/
@[ext]
structure IntegralHeisenberg where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace IntegralHeisenberg

open Multiplicative
open scoped commutatorElement

instance : One IntegralHeisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Mul IntegralHeisenberg :=
  ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩⟩
instance : Inv IntegralHeisenberg := ⟨fun u ↦ ⟨-u.x, -u.y, u.x * u.y - u.z⟩⟩

@[simp] theorem one_x : (1 : IntegralHeisenberg).x = 0 := rfl
@[simp] theorem one_y : (1 : IntegralHeisenberg).y = 0 := rfl
@[simp] theorem one_z : (1 : IntegralHeisenberg).z = 0 := rfl
@[simp] theorem inv_x (u : IntegralHeisenberg) : (u⁻¹).x = -u.x := rfl
@[simp] theorem inv_y (u : IntegralHeisenberg) : (u⁻¹).y = -u.y := rfl
@[simp] theorem inv_z (u : IntegralHeisenberg) : (u⁻¹).z = u.x * u.y - u.z := rfl
@[simp] theorem mul_x (u v : IntegralHeisenberg) : (u * v).x = u.x + v.x := rfl
@[simp] theorem mul_y (u v : IntegralHeisenberg) : (u * v).y = u.y + v.y := rfl
@[simp] theorem mul_z (u v : IntegralHeisenberg) : (u * v).z = u.z + v.z + u.x * v.y := rfl

instance : Group IntegralHeisenberg where
  mul_assoc u v w := by ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  inv_mul_cancel u := by ext <;> simp

def horizontal : Multiplicative ℤ →* IntegralHeisenberg where
  toFun i := ⟨i.toAdd, 0, 0⟩
  map_one' := rfl
  map_mul' i j := by ext <;> simp

def vertical : Multiplicative ℤ →* IntegralHeisenberg where
  toFun j := ⟨0, j.toAdd, 0⟩
  map_one' := rfl
  map_mul' i j := by ext <;> simp

def central : Multiplicative ℤ →* IntegralHeisenberg where
  toFun k := ⟨0, 0, k.toAdd⟩
  map_one' := rfl
  map_mul' i j := by ext <;> simp

def a := horizontal (ofAdd 1)
def b := vertical (ofAdd 1)
def c := central (ofAdd 1)

theorem central_injective : Function.Injective central :=
  fun _ _ h ↦ toAdd.injective (congrArg z h)

theorem central_commute (k : ℤ) (g : IntegralHeisenberg) : Commute (central (ofAdd k)) g := by
  change central (ofAdd k) * g = g * central (ofAdd k)
  ext <;> simp [central, add_comm]

theorem commutator_eq (g h : IntegralHeisenberg) :
    ⁅g, h⁆ = central (ofAdd (g.x * h.y - h.x * g.y)) := by
  rw [commutatorElement_def]
  ext <;> simp [central]
  ring

theorem a_zpow (i : ℤ) : a ^ i = horizontal (ofAdd i) := by
  simp [a, ← map_zpow, ← ofAdd_zsmul]

theorem b_zpow (i : ℤ) : b ^ i = vertical (ofAdd i) := by
  simp [b, ← map_zpow, ← ofAdd_zsmul]

theorem c_zpow (i : ℤ) : c ^ i = central (ofAdd i) := by
  simp [c, ← map_zpow, ← ofAdd_zsmul]

theorem rectangle (i j : ℤ) : ⁅a ^ i, b ^ j⁆ = central (ofAdd (i * j)) := by
  rw [commutator_eq, a_zpow, b_zpow]
  simp [horizontal, vertical]

theorem commutator_ab : ⁅a, b⁆ = c := by simpa [c] using rectangle 1 1

theorem normal_form (g : IntegralHeisenberg) : b ^ g.y * a ^ g.x * c ^ g.z = g := by
  rw [a_zpow, b_zpow, c_zpow]
  ext <;> simp [horizontal, vertical, central]

/-- The two elementary horizontal generators. -/
def generators : Group.Generators IntegralHeisenberg Bool where
  val t := if t then b else a
  closure_eq_top := by
    let H := Subgroup.closure (Set.range (fun t : Bool ↦ if t then b else a))
    have ha : a ∈ H := Subgroup.subset_closure ⟨false, rfl⟩
    have hb : b ∈ H := Subgroup.subset_closure ⟨true, rfl⟩
    have hc : c ∈ H := by
      rw [← commutator_ab, commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
    rw [Subgroup.eq_top_iff']
    intro g
    rw [← normal_form g]
    exact H.mul_mem (H.mul_mem (H.zpow_mem hb _) (H.zpow_mem ha _)) (H.zpow_mem hc _)

end IntegralHeisenberg
