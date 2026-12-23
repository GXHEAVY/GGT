/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.VirtuallyAbelian
import GGT.Growth.Fibres
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases

/-!
# The wallpaper group p4

**Source.** Siqi Huang, *Applications of Group Actions in Coloring Problems and
Wallpaper Groups*, §2.6, Case 2.6.1.
<https://digicoll.lib.berkeley.edu/record/313094/files/2025Spring_Huang_Siqi.pdf#page=34>
We model square-lattice translations and quarter-turns by a semidirect product.
The generating family and the application of the growth theorem are ours.
-/

@[expose] public section

open IntLattice Multiplicative SemidirectProduct

namespace WallpaperP4

abbrev Plane := Lattice 2
abbrev C4 := Multiplicative (ZMod 4)

/-- Counterclockwise rotation by a quarter-turn. -/
def quarterTurn : MulAut Plane where
  toFun x := ofAdd ![-x.toAdd 1, x.toAdd 0]
  invFun x := ofAdd ![x.toAdd 1, -x.toAdd 0]
  left_inv x := by
    apply toAdd.injective
    funext i
    fin_cases i <;> simp
  right_inv x := by
    apply toAdd.injective
    funext i
    fin_cases i <;> simp
  map_mul' x y := by
    apply toAdd.injective
    funext i
    fin_cases i <;> simp [add_comm]

theorem quarterTurn_pow_four : quarterTurn ^ 4 = 1 := by
  apply MulEquiv.ext
  intro x
  change quarterTurn (quarterTurn (quarterTurn (quarterTurn x))) = x
  apply toAdd.injective
  funext i
  fin_cases i <;> simp [quarterTurn]

/-- The four rotations, indexed by the number of quarter-turns modulo four. -/
def rotations : C4 →* MulAut Plane where
  toFun k := quarterTurn ^ k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ quarterTurn_pow_four, pow_add]

/-- The element `(v,k)` rotates first, then translates by `v`. -/
abbrev G := Plane ⋊[rotations] C4

/-- The translation embedding. -/
def translation : Plane →* G := inl

theorem translation_index : translation.range.index = 4 := by
  rw [translation, range_inl_eq_ker_rightHom, ← MonoidHom.comap_bot,
    Subgroup.index_comap_of_surjective _ rightHom_surjective, Subgroup.index_bot,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

instance : translation.range.FiniteIndex := ⟨by rw [translation_index]; decide⟩

/-- The natural action on the points of the square lattice. -/
scoped instance : MulAction G Plane where
  smul g x := g.left * rotations g.right x
  one_smul x := by
    change (1 : Plane) * rotations 1 x = x
    simp
  mul_smul g h x := by
    change (g * h).left * rotations (g * h).right x =
      g.left * rotations g.right (h.left * rotations h.right x)
    simp [mul_assoc]

theorem smul_origin (g : G) : g • (1 : Plane) = g.left := by
  change g.left * rotations g.right 1 = g.left
  simp

def east : Plane := ofAdd ![1, 0]
def north : Plane := ofAdd ![0, 1]
def turn : G := inr (ofAdd 1)

theorem turn_east : turn • east = north := by
  change (1 : Plane) * (quarterTurn ^ (1 : ZMod 4).val) east = north
  rw [one_mul, ZMod.val_one_eq_one_mod, show 1 % 4 = 1 from rfl, pow_one]
  apply toAdd.injective
  funext i
  fin_cases i <;> simp [east, north, quarterTurn]

theorem turn_translation_ne : turn * translation east ≠ translation east * turn := by
  intro he
  have h := congrArg (fun g : G ↦ g • (1 : Plane)) he
  rw [mul_smul, smul_origin, mul_smul, smul_origin] at h
  change turn • east = translation east • (1 : Plane) at h
  rw [turn_east, smul_origin] at h
  have : (0 : ℤ) = 1 := congrArg (fun v : Plane ↦ v.toAdd 0) h
  omega

private theorem translation_decomposition (x : Plane) :
    east ^ (x.toAdd 0) * north ^ (x.toAdd 1) = x := by
  apply toAdd.injective
  funext i
  fin_cases i <;> simp [east, north, ← ofAdd_zsmul]

private theorem rotation_decomposition (k : C4) : turn ^ k.toAdd.val = inr k := by
  rw [turn, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

/-- Two unit translations and the quarter-turn generate the group. -/
def generators : Group.Generators G (Fin 3) where
  val := ![translation east, translation north, turn]
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    let S := Subgroup.closure (Set.range ![translation east, translation north, turn])
    have he : translation east ∈ S := Subgroup.subset_closure ⟨0, rfl⟩
    have hn : translation north ∈ S := Subgroup.subset_closure ⟨1, rfl⟩
    have ht : turn ∈ S := Subgroup.subset_closure ⟨2, rfl⟩
    have hx : translation g.left ∈ S := by
      rw [← translation_decomposition g.left, map_mul, map_zpow, map_zpow]
      exact S.mul_mem (S.zpow_mem he _) (S.zpow_mem hn _)
    have hk : inr g.right ∈ S := by
      rw [← rotation_decomposition g.right]
      exact S.pow_mem ht _
    exact (inl_left_mul_inr_right g) ▸ S.mul_mem hx hk

/-- Quadratic growth holds for every finite generating family of p4. -/
theorem quadratic_growth {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    HasPolynomialGrowthOfDegree P.wordGrowth 2 :=
  P.polynomialGrowth_of_finiteIndex_lattice translation inl_injective

open Set
open scoped ENNReal Pointwise

/-- Every lattice point in the orbit ball is the image of at most four elements
of the word ball, one for each possible rotational part. -/
theorem wordGrowth_le_four_mul {ι : Type*} [Finite ι] (P : Group.Generators G ι) (r : ℕ) :
    P.wordGrowth r ≤ 4 * (P.schreierBall (1 : Plane) r).ncard := by
  have hm : MapsTo (fun g : G ↦ g.left) {g | P.wordLength g ≤ r}
      (P.schreierBall (1 : Plane) r) :=
    fun g hg ↦ P.mem_schreierBall_iff.mpr ⟨g, hg, smul_origin g⟩
  refine hm.ncard_le_mul_of_fibres (P.finite_wordBall _) (P.finite_schreierBall _ _) ?_
  intro v _
  have hc : (univ : Set C4).ncard = 4 := by
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine le_trans ?_ hc.le
  refine ncard_le_ncard_of_injOn SemidirectProduct.right (fun _ _ ↦ mem_univ _) ?_
  intro g hg h hh he
  exact SemidirectProduct.ext (hg.2.trans hh.2.symm) he

/-- The orbit count has the same degree, even though different rotations can coincide
at the origin. -/
theorem quadratic_orbit_growth {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    HasPolynomialGrowthOfDegree (fun r ↦ (P.schreierBall (1 : Plane) r).ncard) 2 := by
  obtain ⟨a, b, ha, hb, h⟩ := quadratic_growth P
  refine ⟨a * 4, b, by positivity, hb, fun r hr ↦ ?_⟩
  rw [Nat.mul_assoc]
  exact ⟨(h r hr).1.trans (Nat.mul_le_mul_left _ (wordGrowth_le_four_mul P r)),
    (P.ncard_schreierBall_le _ r).trans (h r hr).2⟩

/-- With the displayed generators the quarter-turn already fixes the origin at
radius one, so the orbit count is strictly smaller at every positive radius. -/
theorem orbit_lt_wordGrowth {r : ℕ} (hr : 0 < r) :
    (generators.schreierBall (1 : Plane) r).ncard < generators.wordGrowth r := by
  refine lt_of_le_of_ne (generators.ncard_schreierBall_le _ _) fun he ↦ ?_
  have ht : generators.wordLength turn ≤ 1 := by
    exact (generators.wordLength_le_iff _).mpr ⟨[(2, true)], le_rfl, by simp [generators]⟩
  have hfix : turn ∈ MulAction.stabilizer G (1 : Plane) :=
    MulAction.mem_stabilizer_iff.mpr (smul_origin turn)
  have heq := (generators.ncard_schreierBall_eq_iff _ _).mp he turn hfix (by omega)
  have : (1 : ZMod 4) = 0 := congrArg (fun g : G ↦ g.right.toAdd) heq
  exact absurd this (by decide)

/-- The translation subgroup also supplies an amenability proof for p4. -/
theorem amenable :
    ∃ m : Set G → ℝ≥0∞, m univ = 1 ∧
      (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
      ∀ (g : G) (s : Set G), m (g • s) = m s :=
  generators.amenable_of_finiteIndex_lattice translation inl_injective

end WallpaperP4
