/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNN
public import GGT.Ends.QNormal

/-!
# HNN extensions of one-ended groups

**Sources.** Peterson and Thom,
[§5.1](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18)
give the definition of q-normality. The HNN relation in
[*Groups acting on trees*, §4](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5)
makes the base q-normal when the associated subgroups are infinite.
We use Mathlib's convention for the stable letter.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension Subgroup
open scoped Pointwise

variable {G ι : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

/-- Add a single new letter to the given generators of the base. -/
def generators (P : Group.Generators G ι) : Group.Generators E (Option ι) where
  val := fun i ↦ i.elim t (fun j ↦ of (P.val j))
  closure_eq_top := by
    let S := Subgroup.closure (Set.range fun i : Option ι ↦ i.elim (t : E) (fun j ↦ of (P.val j)))
    have ht : (t : E) ∈ S := subset_closure ⟨none, rfl⟩
    have hs : ⊤ ≤ S.comap (of : G →* E) := by
      rw [← P.closure_eq_top, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact subset_closure ⟨some i, rfl⟩
    apply top_unique
    intro g _
    exact HNNExtension.induction_on (motive := fun x ↦ x ∈ S) g
      (fun x ↦ hs (mem_top x)) ht (fun _ _ ↦ S.mul_mem) (fun _ ↦ S.inv_mem)

theorem fg [Group.FG G] : Group.FG E := by
  obtain ⟨_, ⟨P⟩⟩ :=
    Group.fg_iff_nonempty_finite_generators.mp (show Group.FG G from inferInstance)
  exact (generators φ P).fg

/-- The intersection of the base and its conjugate contains the image of B. -/
theorem infinite_inf_conj [Infinite A] :
    Infinite ↥(base φ ⊓ MulAut.conj (t : E) • base φ) := by
  let J := base φ ⊓ MulAut.conj (t : E) • base φ
  let i (a : A) : J :=
    ⟨of (φ a : G), ⟨_, rfl⟩, of (a : G), ⟨_, rfl⟩, (equiv_eq_conj (φ := φ) a).symm⟩
  apply Infinite.of_injective i
  intro a b he
  have e : (of (φ a : G) : E) = of (φ b : G) := congrArg Subtype.val he
  exact φ.injective (Subtype.ext (of_injective φ e))

theorem isQNormal_base [Infinite A] : (base φ).IsQNormal := by
  have : Infinite G := Infinite.of_injective _ A.subtype_injective
  have hi : Infinite (base φ) :=
    Infinite.of_injective _ (MonoidHom.ofInjective (of_injective φ)).injective
  let S := {g : E | Infinite ↥(base φ ⊓ MulAut.conj g • base φ)}
  refine ⟨hi, top_unique ?_⟩
  intro g _
  refine HNNExtension.induction_on (motive := fun x ↦ x ∈ Subgroup.closure S) g ?_
    (subset_closure (infinite_inf_conj φ)) (fun _ _ ↦ (Subgroup.closure S).mul_mem)
    (fun _ ↦ (Subgroup.closure S).inv_mem)
  intro a
  apply Subgroup.subset_closure
  change Infinite ↥(base φ ⊓ MulAut.conj (of a : E) • base φ)
  rw [conj_smul_eq_self_of_mem (show (of a : E) ∈ base φ from ⟨a, rfl⟩), inf_idem]
  exact hi

theorem oneEnded_of_base [Infinite A] (h : Group.OneEnded G) : Group.OneEnded E := by
  have := h.fg
  have := fg φ
  have hb : Group.OneEnded (base φ) := h.of_equiv (MonoidHom.ofInjective (of_injective φ))
  exact hb.of_qNormal (isQNormal_base φ)

end BassSerre.HNN
