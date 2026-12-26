/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallRepresentation
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Choosing a finite field from the Coxeter matrix

**Source.** Mathlib's
[primes congruent to one](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/NumberTheory/PrimesCongruentOne.lean#L27-L31)
supply a field with all required roots of unity. We need the finite
exponents, with no condition at entries denoting infinity.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B W : Type*} [Group W] (M : CoxeterMatrix B)

/-- The prime field contains primitive roots of order twice each
off-diagonal finite exponent. -/
def IsWallPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∀ i j, 1 < M i j → 2 * M i j ∣ p - 1

instance [Fintype B] (p : ℕ) : Decidable (M.IsWallPrime p) := by
  unfold IsWallPrime
  refine @instDecidableAnd _ _ inferInstance ?_
  refine @Fintype.decidableForallFintype _ _ (fun i ↦ ?_) _
  refine @Fintype.decidableForallFintype _ _ (fun j ↦ ?_) _
  infer_instance

theorem exists_wallPrime [Finite B] : ∃ p, M.IsWallPrime p := by
  classical
  let := Fintype.ofFinite B
  let m := Finset.univ.sup fun x : B × B ↦ 2 * M x.1 x.2
  obtain ⟨p, hp, h2, hc⟩ := Nat.exists_prime_gt_modEq_one 2 (Nat.factorial_ne_zero m)
  have hd : m.factorial ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hc.symm
  refine ⟨p, hp, fun i j h ↦ dvd_trans (Nat.dvd_factorial (by omega) ?_) hd⟩
  exact Finset.le_sup (f := fun x : B × B ↦ 2 * M x.1 x.2) (Finset.mem_univ (i, j))

/-- Search primes in increasing order for the first suitable field. -/
def wallPrime [Fintype B] : ℕ := Nat.find M.exists_wallPrime

theorem isWallPrime_wallPrime [Fintype B] : M.IsWallPrime M.wallPrime :=
  Nat.find_spec M.exists_wallPrime

private theorem primitive_root (p : ℕ) [Fact p.Prime] {n : ℕ} (hd : n ∣ p - 1) :
    ∃ z : ZMod p, IsPrimitiveRoot z n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at hg
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hr : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
  obtain ⟨k, hk⟩ := hd
  exact ⟨_, IsPrimitiveRoot.pow hp hr (hk.trans (Nat.mul_comm _ _))⟩

/-- A suitable prime yields coefficients over its prime field. -/
theorem IsWallPrime.reflectionData {p : ℕ} [Fact p.Prime] (hp : M.IsWallPrime p) :
    Nonempty (CoxeterSystem.ReflectionData M (ZMod p)) := by
  classical
  choose z hz using fun n (hn : n ∣ p - 1) ↦ primitive_root p hn
  let a (m : ℕ) : ZMod p :=
    if m = 1 then 2 else if h : 2 * m ∣ p - 1 then -(z _ h + (z _ h)⁻¹) else 0
  refine ⟨⟨fun i j ↦ a (M i j), fun i ↦ by simp [a], fun i j ↦ by rw [M.symmetric i j], ?_⟩⟩
  intro i j hij
  have hd := hp.2 i j hij
  exact ⟨_, hz _ hd, by simp [a, hij.ne', hd]⟩


end CoxeterMatrix
