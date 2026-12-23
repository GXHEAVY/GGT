/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.ChangeGenerators
public import GGT.Growth.Schreier

/-!
# Growth under finite-index inclusions

**Source.** Clara Löh, *Geometric Group Theory*,
[Corollary 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
and
[Prop. 5.2.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=142).
We compare ball counts directly by Schreier rewriting. An embedding may have
non-normal image. The factor in the upper bound is the index of that image.
-/

@[expose] public section

open Set

/-- Multiplying the counts by a fixed natural number preserves subexponential growth. -/
theorem HasSubexponentialGrowth.const_mul {v : ℕ → ℕ} (h : HasSubexponentialGrowth v)
    (k : ℕ) : HasSubexponentialGrowth (fun n ↦ k * v n) := by
  intro c hc
  simpa only [Nat.cast_mul, mul_div_assoc, mul_zero] using (h c hc).const_mul (k : ℝ)

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)

/-- Word ball counts, used with finite generating families. -/
noncomputable def wordGrowth (r : ℕ) : ℕ := {g | P.wordLength g ≤ r}.ncard

variable [Finite ι] [Finite κ]

theorem wordGrowth_mono : Monotone P.wordGrowth :=
  fun _ _ h ↦ ncard_le_ncard (fun _ hg ↦ le_trans hg h) (P.finite_wordBall _)

theorem wordGrowth_pos (r : ℕ) : 0 < P.wordGrowth r :=
  (ncard_pos (P.finite_wordBall r)).mpr ⟨1, by simp⟩

/-- An embedded subgroup has at most the growth of the ambient group. -/
theorem wordGrowth_le_of_injective (f : H →* G) (hf : Function.Injective f) :
    ∃ C : ℕ, 0 < C ∧ ∀ r, Q.wordGrowth r ≤ P.wordGrowth (C * r) := by
  obtain ⟨C, hC, h⟩ := Q.exists_wordLength_map_le P f
  refine ⟨C, hC, fun r ↦ ncard_le_ncard_of_injOn f ?_ hf.injOn (P.finite_wordBall _)⟩
  exact fun g hg ↦ (h g).trans (Nat.mul_le_mul_left C hg)

/-- A word ball is covered by translates of the word ball in the subgroup,
one translate per right coset. -/
theorem wordGrowth_le_index_mul_schreier {K : Subgroup G} [K.FiniteIndex]
    {R : Set G} (hR : Subgroup.IsComplement K R) (h1 : 1 ∈ R) (r : ℕ) :
    P.wordGrowth r ≤ K.index * (P.schreierGenerators hR h1).wordGrowth r := by
  have := hR.finite_right.to_subtype
  let S := P.schreierGenerators hR h1
  let A := {k | S.wordLength k ≤ r}
  let m : G × K → G := fun p ↦ p.2.val * p.1
  have hfin := hR.finite_right.prod (S.finite_wordBall r)
  have hsub : {g | P.wordLength g ≤ r} ⊆ m '' (R ×ˢ A) := by
    intro g hg
    obtain ⟨k, t, hk, he⟩ := P.exists_schreier_factor hR h1 g
    exact ⟨(t.val, k), ⟨t.property, hk.trans hg⟩, he⟩
  rw [← hR.ncard_right]
  exact (ncard_le_ncard hsub (hfin.image m)).trans
    ((ncard_image_le hfin).trans_eq ncard_prod)

/-- In the other direction a finite-index embedding costs a rescaling of the
radius and a factor equal to the number of cosets. -/
theorem wordGrowth_le_of_finiteIndex (f : H →* G) (hf : Function.Injective f)
    [f.range.FiniteIndex] :
    ∃ C : ℕ, 0 < C ∧ ∀ r, P.wordGrowth r ≤ f.range.index * Q.wordGrowth (C * r) := by
  obtain ⟨R, hR, h1⟩ := f.range.exists_isComplement_right 1
  have := hR.finite_right.to_subtype
  let e := MonoidHom.ofInjective hf
  obtain ⟨C, hC, h⟩ := Q.wordGrowth_le_of_injective (P.schreierGenerators hR h1)
    e.symm.toMonoidHom e.symm.injective
  exact ⟨C, hC, fun r ↦ (P.wordGrowth_le_index_mul_schreier hR h1 r).trans
    (Nat.mul_le_mul_left _ (h r))⟩

/-- Subexponential word growth passes both ways across a finite-index embedding. -/
theorem subexponential_iff_of_finiteIndex (f : H →* G) (hf : Function.Injective f)
    [f.range.FiniteIndex] :
    HasSubexponentialGrowth P.wordGrowth ↔ HasSubexponentialGrowth Q.wordGrowth := by
  obtain ⟨a, ha, h⟩ := P.wordGrowth_le_of_injective Q f hf
  obtain ⟨b, hb, k⟩ := P.wordGrowth_le_of_finiteIndex Q f hf
  exact ⟨fun hv ↦ (hv.comp_mul ha).mono h,
    fun hv ↦ ((hv.comp_mul hb).const_mul f.range.index).mono k⟩

end Group.Generators
