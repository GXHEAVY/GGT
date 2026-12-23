/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Action
public import GGT.BassSerre.Amalgam
public import GGT.BassSerre.Ends
public import GGT.BassSerre.ProductAmenability
public import GGT.Examples.BaumslagSolitar
public import GGT.Amenability.Integers
public import Mathlib.Data.ZMod.Basic

/-!
# Free and amalgamated products

**Source.** *Groups acting on trees*,
[Theorems 4.3, 4.7 and Corollary 4.15](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
We check the branching conclusion with a degree-two factor, and use the maps
of multiplication by two and three for an infinite edge group.
-/

open Monoid Monoid.Coprod SimpleGraph BassSerre

public section

namespace ProductChecks

abbrev C (n : ℕ) := Multiplicative (ZMod n)

example {ι : Type*} [Finite ι] (P : Group.Generators (C 2 ∗ C 3) ι) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  apply BassSerre.FreeProduct.uncountable_ends P
  · change 2 ≤ Nat.card (ZMod 2)
    simp
  · change 2 ≤ Nat.card (ZMod 3)
    simp
  · right
    change 3 ≤ Nat.card (ZMod 3)
    simp

open BassSerre.FreeProduct

example (K : Subgroup (C 2 ∗ C 3)) [Finite K] :
    ∃ g, K ≤ (first (C 2) (C 3)).map (MulAut.conj g).toMonoidHom ∨
      K ≤ (second (C 2) (C 3)).map (MulAut.conj g).toMonoidHom :=
  finite_subgroup _ _ (BassSerre.FreeProduct.isTree _ _) K

example (g h : C 2 ∗ C 3) :
    edge (first (C 2) (C 3)) (second (C 2) (C 3)) (h * g) =
      edge (first (C 2) (C 3)) (second (C 2) (C 3)) g → h = 1 :=
  (fixes_edge_iff_one _ _ g h).mp

example (a : C 2) (b : C 3) (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬ ∃ v, act (first (C 2) (C 3)) (second (C 2) (C 3)) (inl a * inr b) v = v := by
  obtain ⟨_, h, _⟩ := inl_mul_inr_translates _ _ ha hb
  rintro ⟨v, hv⟩
  exact h.no_fixed (BassSerre.FreeProduct.isTree _ _) v hv

abbrev Z := Multiplicative ℤ

def attach (i : Bool) : Z →* Z where
  toFun x := Multiplicative.ofAdd (if i then 3 * x.toAdd else 2 * x.toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    cases i <;> simp [mul_add]

theorem faithful (i : Bool) : Function.Injective (attach i) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  have he := congrArg Multiplicative.toAdd h
  cases i
  · change 2 * x.toAdd = 2 * y.toAdd at he
    omega
  · change 3 * x.toAdd = 3 * y.toAdd at he
    omega

abbrev T := Amalgam.tree (F := fun _ ↦ Z) attach

example : T.IsTree := Amalgam.isTree _

example :
    let A := Amalgam.factor (F := fun _ ↦ Z) attach false
    let B := Amalgam.factor (F := fun _ ↦ Z) attach true
    ∃ h, h ≠ 1 ∧ edge A B (h * 1) = edge A B 1 := by
  let φ : ∀ _ : Bool, Z →* Z := attach
  let z : Z := Multiplicative.ofAdd 1
  refine ⟨PushoutI.base (G := fun _ ↦ Z) φ z, ?_, ?_⟩
  · rw [← map_one (PushoutI.base (G := fun _ ↦ Z) φ)]
    exact (PushoutI.base_injective (G := fun _ ↦ Z) (φ := φ) faithful).ne
      (show z ≠ 1 by decide)
  · apply (Amalgam.fixes_edge_iff_mem_base (F := fun _ ↦ Z) φ faithful _ _).mpr
    rw [inv_one, one_mul, mul_one]
    exact ⟨z, rfl⟩

open MulAction

example : HasInvariantProbability (C 2 ∗ C 2) (C 2 ∗ C 2) := by
  rw [BassSerre.FreeProduct.amenable_iff]
  change Nat.card (ZMod 2) = 2 ∧ Nat.card (ZMod 2) = 2
  simp

example : ¬ HasInvariantProbability (C 2 ∗ C 3) (C 2 ∗ C 3) := by
  rw [BassSerre.FreeProduct.amenable_iff]
  change ¬ (Nat.card (ZMod 2) = 2 ∧ Nat.card (ZMod 3) = 2)
  simp

theorem attach_index (i : Bool) : (attach i).range.index = if i then 3 else 2 := by
  let k : ℤ := if i then 3 else 2
  have he : attach i = zpowersHom Z (BaumslagSolitar.generator ^ k) := by
    apply MonoidHom.ext_mint
    apply Multiplicative.toAdd.injective
    cases i <;> simp [attach, k, BaumslagSolitar.generator]
  rw [he]
  exact (BaumslagSolitar.index k).trans (by cases i <;> rfl)

example : ¬ HasInvariantProbability (PushoutI (G := fun _ ↦ Z) attach)
    (PushoutI (G := fun _ ↦ Z) attach) := by
  rw [Amalgam.amenable_iff (F := fun _ ↦ Z) attach faithful, attach_index, attach_index]
  simp

example : HasInvariantProbability (PushoutI (G := fun _ ↦ Z) (fun _ : Bool ↦ attach false))
    (PushoutI (G := fun _ ↦ Z) (fun _ : Bool ↦ attach false)) := by
  rw [Amalgam.amenable_iff (F := fun _ ↦ Z) (fun _ : Bool ↦ attach false) (fun _ ↦ faithful false)]
  have h : HasInvariantProbability Z Z := Int.exists_translation_invariant_probability
  simp [attach_index, h]

example {ι : Type*} (P : Group.Generators (PushoutI (G := fun _ ↦ Z) attach) ι) :
    Uncountable T.end ∧ Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  have ha := Amalgam.factor_relIndex (F := fun _ ↦ Z) attach faithful (by decide : false ≠ true)
  have hb := Amalgam.factor_relIndex (F := fun _ ↦ Z) attach faithful (by decide : true ≠ false)
  rw [attach_index] at ha hb
  constructor
  · apply uncountable_tree_ends _ _ (Amalgam.isTree (F := fun _ ↦ Z) attach)
    · rw [ha]; decide
    · rw [hb]; decide
    · rw [ha, hb]; decide
  · apply Amalgam.one_end (F := fun _ ↦ Z) attach faithful P
    intro i
    rw [attach_index]
    cases i <;> decide

example {ι : Type*}
    (P : Group.Generators (PushoutI (G := fun _ ↦ Z) (fun _ : Bool ↦ attach false)) ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  apply Amalgam.one_end (F := fun _ ↦ Z) (fun _ ↦ attach false) (fun _ ↦ faithful false) P
  intro i
  rw [attach_index]
  decide

end ProductChecks
