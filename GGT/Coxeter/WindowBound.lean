/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Windows
public import GGT.Presentation.StablePowers
import Mathlib.Tactic.Linarith

/-!
# A wall bound on stable length from one-letter extensions

**Source.** Dyer, [equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion cocycle. Squaring cancels every fixed inversion and may
cancel more. We compare the resulting bound with a periodic word test.
-/

@[expose] public section

namespace CoxeterSystem

open Set
open scoped symmDiff

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem ncard_symmDiff_le_moved {α : Type*} (e : Equiv.Perm α)
    (s : Set α) (hs : s.Finite) :
    (s ∆ (e '' s)).ncard ≤ 2 * {x ∈ s | e x ≠ x}.ncard := by
  let t := {x ∈ s | e x ≠ x}
  have ht : t.Finite := hs.sep _
  have hsub : s ∆ (e '' s) ⊆ t ∪ (e '' t) := by
    rintro x (⟨hx, hn⟩ | ⟨⟨y, hy, rfl⟩, hn⟩)
    · exact Or.inl ⟨hx, fun he ↦ hn ⟨x, hx, he⟩⟩
    · exact Or.inr ⟨y, ⟨hy, fun he ↦ hn (he.symm ▸ hy)⟩, rfl⟩
  refine (ncard_le_ncard hsub (ht.union (ht.image e))).trans ((ncard_union_le _ _).trans ?_)
  rw [ncard_image_of_injective _ e.injective, two_mul]

/-- This estimate holds for every group element, before choosing a word. -/
theorem length_sq_le_twice_moved (x : W) :
    cs.length (x ^ 2) ≤ 2 * {t ∈ cs.leftInversions x | MulAut.conj x t ≠ t}.ncard := by
  rw [← cs.ncard_leftInversions, pow_two, cs.leftInversions_mul]
  exact ncard_symmDiff_le_moved (MulAut.conj x).toEquiv _ (cs.finite_leftInversions x)

variable {w : List (B × Bool)}
local notation "P" => cs.generators

/-- For every cyclic geodesic the one-letter count bounds the speed from above. -/
theorem stableWordLength_le_card_geodesicOffsets (h : (P).HasLocalPowers w.length w) :
    (P).stableWordLength ((P).wordProd w) ≤
      ((P).geodesicOffsets (w.length + 1) w).card := by
  rw [cs.card_geodesicOffsets_eq_moved h]
  have hl := (P).stableWordLength_le_length ((P).wordProd w ^ 2)
  rw [Group.Generators.stableWordLength_pow, cs.generators_wordLength, Nat.cast_ofNat] at hl
  have he := cs.length_sq_le_twice_moved ((P).wordProd w)
  exact le_of_mul_le_mul_left (hl.trans (by exact_mod_cast he)) (by norm_num : (0 : ℝ) < 2)

end CoxeterSystem
