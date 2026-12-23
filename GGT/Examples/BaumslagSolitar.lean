/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNNEnds
public import GGT.Growth.WordLength
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Baumslag–Solitar groups as HNN extensions

**Source.** Forester, *Incommensurable lattices in Baumslag–Solitar complexes*,
[(3.4) and §4](https://math.ou.edu/~forester/papers/lattices10.pdf).
We allow any nonzero signed exponents. The stable letter takes the m-th
power of the generator to its n-th power by conjugation. For the group end
count we use [Conner and Mihalik, Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf).
-/

@[expose] public section

namespace BaumslagSolitar

open Multiplicative Subgroup HNNExtension

abbrev Z := Multiplicative ℤ

def generator : Z := ofAdd 1

theorem powers_top : zpowers generator = ⊤ := by
  apply eq_top_iff.mpr
  exact fun x _ ↦ ⟨x.toAdd, by apply toAdd.injective; simp [generator]⟩

theorem index (m : ℤ) : (zpowers (generator ^ m)).index = m.natAbs := by
  have ho : orderOf generator = 0 := by
    rw [orderOf_eq_zero_iff, ← infinite_zpowers, powers_top]
    exact topEquiv.symm.toEquiv.infinite_iff.mp inferInstance
  rw [index_zpowers_zpow powers_top, ho, Nat.cast_zero, Int.gcd_zero_right]

variable (m n : ℤ) [NeZero m] [NeZero n]

/-- The chosen generator of the subgroup of multiples of m. -/
noncomputable def scale : Z ≃* zpowers (generator ^ m) :=
  MonoidHom.ofInjective (f := zpowersHom Z (generator ^ m)) (by
    intro x y he
    have h := congrArg toAdd he
    simp [generator] at h
    exact h.resolve_right (NeZero.ne m))

theorem scale_apply (x : Z) :
    (scale m x : Z) = (generator ^ m) ^ x.toAdd := rfl

noncomputable def attach : zpowers (generator ^ m) ≃* zpowers (generator ^ n) :=
  (scale m).symm.trans (scale n)

@[simp] theorem attach_scale (x : Z) : attach m n (scale m x) = scale n x :=
  by simp [attach]

abbrev BS := HNNExtension Z _ _ (attach m n)

noncomputable def a : BS m n := of generator

theorem relation : t * a m n ^ m * t⁻¹ = a m n ^ n := by
  have he := equiv_eq_conj (φ := attach m n) (scale m generator)
  rw [attach_scale, scale_apply, scale_apply] at he
  rw [a, ← map_zpow, ← map_zpow]
  simpa only [show generator.toAdd = 1 from rfl, zpow_one] using he.symm

variable {H : Type*} [Group H]

/-- Prescribing the two generators determines any homomorphism. -/
@[ext] theorem hom_ext {f g : BS m n →* H}
    (ha : f (a m n) = g (a m n)) (ht : f t = g t) : f = g :=
  HNNExtension.hom_ext (MonoidHom.ext_mint ha) ht

/-- The single relation on the two generators suffices to define a homomorphism. -/
noncomputable def lift (x y : H) (h : y * x ^ m * y⁻¹ = x ^ n) : BS m n →* H :=
  HNNExtension.lift (zpowersHom H x) y (by
    intro b
    obtain ⟨k, rfl⟩ := (scale m).surjective b
    rw [attach_scale, scale_apply, scale_apply, map_zpow, map_zpow, map_zpow, map_zpow]
    have e : zpowersHom H x generator = x := zpow_one _
    rw [e, ← mul_inv_eq_iff_eq_mul]
    exact (map_zpow (MulAut.conj y) (x ^ m) k.toAdd).trans
      (congrArg (fun u ↦ u ^ k.toAdd) h))

@[simp] theorem lift_a (x y : H) (h : y * x ^ m * y⁻¹ = x ^ n) :
    lift m n x y h (a m n) = x := by
  rw [lift, a, HNNExtension.lift_of]
  exact zpow_one _

@[simp] theorem lift_t (x y : H) (h : y * x ^ m * y⁻¹ = x ^ n) :
    lift m n x y h t = y := by
  rw [lift, HNNExtension.lift_t]

/-- The usual generating pair, with the base generator first. -/
noncomputable def generators : Group.Generators (BS m n) Bool where
  val i := if i then t else a m n
  closure_eq_top := by
    let S := Subgroup.closure (Set.range fun i : Bool ↦ if i then t else a m n)
    have ha : a m n ∈ S := Subgroup.subset_closure ⟨false, rfl⟩
    have ht : (t : BS m n) ∈ S := Subgroup.subset_closure ⟨true, rfl⟩
    rw [Subgroup.eq_top_iff']
    intro x
    refine HNNExtension.induction_on x ?_ ht (fun _ _ ↦ S.mul_mem) (fun _ ↦ S.inv_mem)
    intro z
    have hz : z ∈ zpowers generator := powers_top.symm ▸ Subgroup.mem_top z
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hz
    rw [map_zpow]
    exact S.zpow_mem ha i

theorem a_infinite : ¬ IsOfFinOrder (a m n) := by
  rw [a, (of_injective (attach m n)).isOfFinOrder_iff, ← infinite_zpowers, powers_top]
  exact topEquiv.symm.toEquiv.infinite_iff.mp inferInstance

theorem finite_cosets (k : ℤ) [NeZero k] : Finite (Z ⧸ zpowers (generator ^ k)) :=
  Nat.finite_of_card_ne_zero (by
    rw [← index_eq_card, index]
    exact Int.natAbs_ne_zero.mpr (NeZero.ne k))

/-- Number of neighbours in the Bass–Serre tree, allowing either sign. -/
theorem valence (x : BassSerre.HNN.Vertex (attach m n)) :
    ((BassSerre.HNN.graph (attach m n)).neighborSet x).ncard = m.natAbs + n.natAbs := by
  let := finite_cosets m
  let := finite_cosets n
  rw [BassSerre.HNN.valence, index, index, add_comm]

theorem torsionFree : IsMulTorsionFree (BS m n) :=
  (BassSerre.HNN.torsionFree_iff (attach m n)).mpr inferInstance

/-- The base stabiliser contains an embedded infinite cyclic group. -/
theorem infinite_stabilizer (x : BassSerre.HNN.Vertex (attach m n)) :
    Infinite (MulAction.stabilizer (BS m n) x) := by
  obtain ⟨g, rfl⟩ := BassSerre.HNN.exists_vertex (attach m n) x
  rw [BassSerre.HNN.stabilizer_vertex]
  let f := (MulAut.conj g).toMonoidHom.comp (of : Z →* BS m n)
  have hf : Function.Injective f := (MulAut.conj g).injective.comp (of_injective _)
  let u : Z → ((BassSerre.HNN.base (attach m n)).map (MulAut.conj g).toMonoidHom) :=
    fun z ↦ ⟨f z, of z, ⟨z, rfl⟩, rfl⟩
  exact Infinite.of_injective u fun _ _ h ↦ hf (congrArg Subtype.val h)

/-- This counts ends of the tree. The group has infinite vertex stabilisers. -/
theorem tree_ends (h : 3 ≤ m.natAbs + n.natAbs) :
    Uncountable (BassSerre.HNN.graph (attach m n)).end :=
  (BassSerre.HNN.isTree _).uncountable_ends fun x ↦ h.trans_eq (valence m n x).symm

/-- Every nonzero signed pair gives a one-ended group, even when the tree branches. -/
theorem one_end {ι : Type*} (P : Group.Generators (BS m n) ι) :
    Nat.card (SimpleGraph.mulCayley (Set.range P.val)).end = 1 := by
  let := finite_cosets m
  let := finite_cosets n
  exact BassSerre.HNN.one_end (attach m n) P

end BaumslagSolitar
