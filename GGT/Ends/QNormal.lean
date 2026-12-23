/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Gluing

/-!
# One end from a q-normal subgroup

**Sources.** Peterson and Thom,
[§5.1](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18)
give the definition of q-normality. We apply the almost invariant subset
criterion recalled by
[Scott and Swarup, §2](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25).
Infinite intersections for a generating set suffice when the subgroup has one end.
-/

@[expose] public section

open Filter Subgroup
open scoped Pointwise

variable {G X : Type*} [Group G] {H : Subgroup G}

/-- The elements taking the subgroup to a conjugate with infinite intersection
generate the ambient group. -/
def Subgroup.IsQNormal (H : Subgroup G) : Prop :=
  Infinite H ∧ Subgroup.closure {g : G | Infinite ↥(H ⊓ MulAut.conj g • H)} = ⊤

namespace Group.OneEnded

/-- Right translation by a single element compares the two eventual coset values. -/
theorem coset_value_mul_of_infinite_inf {f c : G → X}
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x)
    (hc : ∀ x : G, ∀ᶠ k : H in cofinite, f (x * k.val) = c x)
    (g : G) (hi : Infinite ↥(H ⊓ MulAut.conj g • H)) (x : G) : c (x * g) = c x := by
  let J := H ⊓ MulAut.conj g • H
  have hiJ := Subgroup.inclusion_injective (show J ≤ H from inf_le_left)
  let j (k : J) : H :=
    ⟨g⁻¹ * k.val * g, by
      have hm := mem_pointwise_smul_iff_inv_smul_mem.mp k.property.2
      simpa [MulAut.smul_def, MulAut.conj_apply] using hm⟩
  have hj : Function.Injective j := by
    intro a b he
    have e : g⁻¹ * a.val * g = g⁻¹ * b.val * g := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel (mul_right_cancel e))
  have hk : Function.Injective (fun k : J ↦ x * k.val) :=
    (mul_right_injective x).comp Subtype.val_injective
  have he₁ := hiJ.tendsto_cofinite.eventually (hc x)
  have he₂ := hj.tendsto_cofinite.eventually (hc (x * g))
  obtain ⟨k, ha, hb, he⟩ :=
    (he₁.and (he₂.and (hk.tendsto_cofinite.eventually (hf g)))).exists
  change f (x * k.val) = c x at ha
  change f (x * g * (g⁻¹ * k.val * g)) = c (x * g) at hb
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right] at hb
  exact hb.symm.trans (he.trans ha)

theorem of_qNormal [FG G] (h : OneEnded H) (hq : H.IsQNormal) : OneEnded G := by
  have := h.infinite
  have : Infinite G := Infinite.of_injective _ H.subtype_injective
  apply of_eventually_constant
  intro f hf
  choose c hc using h.coset_value hf
  have le : ⊤ ≤ Function.rightPeriods c := by
    rw [← hq.2, Subgroup.closure_le]
    exact fun g hg ↦ coset_value_mul_of_infinite_inf hf hc g hg
  refine ⟨c 1, Subgroup.FG.eventually_constant_of_cosets (A := H) h.fg hf ?_⟩
  intro x
  have hx : c (1 * x) = c 1 := le (mem_top x) 1
  rw [one_mul] at hx
  rw [← hx]
  exact hc x

end Group.OneEnded
