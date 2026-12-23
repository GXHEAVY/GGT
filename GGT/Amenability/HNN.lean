/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Ascending
public import Mathlib.GroupTheory.HNNExtension

/-!
# Amenability of ascending HNN extensions

**Source.** Löh, *Ergodic Theory of Groups*,
[Prop. 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
Either associated subgroup may be the entire base. The choice determines
whether we average along the stable letter or its inverse.
-/

public section

open MulAction Set

namespace HNNExtension

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

/-- Every subgroup containing the base and the stable letter is the whole group. -/
theorem eq_top_of_of_t {S : Subgroup E} (ho : ∀ a : G, of a ∈ S) (ht : t ∈ S) :
    S = ⊤ := by
  rw [Subgroup.eq_top_iff']
  exact fun x ↦ induction_on x ho ht (fun _ _ ↦ S.mul_mem) (fun _ ↦ S.inv_mem)

/-- The base embeds in every HNN extension. For an ascending extension
the converse implication follows by averaging along the stable letter. -/
theorem amenable_iff_of_ascending (hasc : A = ⊤ ∨ B = ⊤) :
    HasInvariantProbability E E ↔ HasInvariantProbability G G := by
  refine ⟨fun h ↦ h.of_injective of (of_injective φ), fun h ↦ ?_⟩
  have ho (u : E) (a : G) :
      of a ∈ Subgroup.closure (insert u (range (of : G →* E))) :=
    Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  rcases hasc with ha | hb
  · apply h.of_ascending of (t : E)
    · intro g
      let a : A := ⟨g, ha.symm ▸ Subgroup.mem_top g⟩
      exact ⟨φ a, t_mul_of a⟩
    · exact eq_top_of_of_t φ (ho t) (Subgroup.subset_closure (Or.inl rfl))
  · apply h.of_ascending of (t⁻¹ : E)
    · intro g
      let b : B := ⟨g, hb.symm ▸ Subgroup.mem_top g⟩
      exact ⟨φ.symm b, inv_t_mul_of b⟩
    · exact eq_top_of_of_t φ (ho t⁻¹)
        ((Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (Or.inl rfl)))

end HNNExtension
