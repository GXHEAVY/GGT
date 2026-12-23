/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.BaumslagSolitarGrowth
public import GGT.Examples.BaumslagSolitarAmenability
public import GGT.FreeGroup.Nonamenable

/-!
# Baumslag–Solitar examples

**Sources.** Forester, [(3.4) and §4](https://math.ou.edu/~forester/papers/lattices10.pdf),
and Cyr, Franks, Kra and Petite,
[Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6).
In BS(2,3) the square of the base generator distinguishes the incoming and
outgoing edges at the base vertex. The amenability criterion is stated in
[*On the space of subgroups of Baumslag–Solitar groups I*, p. 3](https://arxiv.org/pdf/2210.14990).
-/

public section

namespace BaumslagSolitarChecks

open BaumslagSolitar HNNExtension BassSerre.HNN

example (x : Vertex (attach 2 3)) :
    ((graph (attach 2 3)).neighborSet x).ncard = 5 := by
  rw [valence 2 3]
  decide

local instance : NeZero (-2 : ℤ) := ⟨by decide⟩

example (x : Vertex (attach (-2) 3)) :
    ((graph (attach (-2) 3)).neighborSet x).ncard = 5 := by
  rw [BaumslagSolitar.valence (-2) 3]
  decide

example : Uncountable (graph (attach 2 3)).end ∧
    Nat.card (SimpleGraph.mulCayley (Set.range (generators 2 3).val)).end = 1 :=
  ⟨tree_ends 2 3 (by decide), BaumslagSolitar.one_end 2 3 _⟩

local instance : NeZero (-1 : ℤ) := ⟨by decide⟩

example {ι : Type*} (P : Group.Generators (BS (-1) 1) ι) :
    Nat.card (SimpleGraph.mulCayley (Set.range P.val)).end = 1 :=
  BaumslagSolitar.one_end _ _ P

example :
    let φ := attach 2 3
    let h := a 2 3 ^ (2 : ℤ)
    edge φ (h * t⁻¹) = edge φ t⁻¹ ∧ edge φ h ≠ edge φ 1 := by
  dsimp only
  constructor
  · simpa only [one_mul, mul_one, inv_one, a, map_zpow] using
      (fixes_incoming_iff (attach 2 3) 1 (of (generator ^ (2 : ℤ)))).mpr
        (by simp only [inv_one, one_mul, mul_one]
            exact Subgroup.mem_map_of_mem of (Subgroup.mem_zpowers _))
  · rw [ne_eq, eq_comm, edge_eq, inv_one, one_mul, a, ← map_zpow,
      Subgroup.mem_map_iff_mem (of_injective _), Subgroup.mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have h := congrArg Multiplicative.toAdd hk
    simp [generator] at h
    omega

example (r : ℕ) : 2 ^ r ≤ (generators 1 2).wordGrowth (3 * r) :=
  pow_le_wordGrowth 2 (by decide) r

example : ¬ HasSubexponentialGrowth (generators 1 2).wordGrowth :=
  not_subexponential 2 (by decide) _

example : ¬ Int.unitStep.IsQuasiIsometricEmbedding (generators 1 2) (of : Z →* BS 1 2) :=
  distorted 2 (by decide) _ _

example (H : Type*) [Group H] (x y : H) (h : y * x ^ (2 : ℤ) * y⁻¹ = x ^ (3 : ℤ)) :
    ∃! f : BS 2 3 →* H, f (a 2 3) = x ∧ f t = y := by
  refine ⟨BaumslagSolitar.lift 2 3 x y h, by simp, ?_⟩
  rintro f ⟨hx, hy⟩
  exact BaumslagSolitar.hom_ext _ _ (by simpa using hx) (by simpa using hy)

open MulAction

example : HasInvariantProbability (BS 1 2) (BS 1 2) ∧
    ¬ HasSubexponentialGrowth (generators 1 2).wordGrowth :=
  ⟨(BaumslagSolitar.amenable_iff 1 2).mpr (by decide), not_subexponential 2 (by decide) _⟩

example : ¬ HasInvariantProbability (BS 2 3) (BS 2 3) := by
  rw [BaumslagSolitar.amenable_iff]
  decide

example : HasInvariantProbability (BS (-2) 1) (BS (-2) 1) :=
  (BaumslagSolitar.amenable_iff _ _).mpr (by decide)

example (f : FreeGroup Bool →* BS 1 2) : ¬ Function.Injective f :=
  FreeGroup.not_injective_of_amenable ((BaumslagSolitar.amenable_iff 1 2).mpr (by decide)) f

end BaumslagSolitarChecks
