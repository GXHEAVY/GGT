/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.Schreier

/-!
# Quantitative Schreier rewriting

**Source.** [Schreier's lemma, Lemma 1](https://planetmath.org/schreierslemma)
rewrites a word from left to right using a transversal of the right cosets.
We include both signs in the indexing family and keep the length bound at each step.
Mathlib's `Subgroup.closure_mul_image_eq_top` supplies generation.
-/

@[expose] public section

namespace Group.Generators

open Subgroup Set

variable {G ι : Type*} [Group G] (P : Generators G ι)
  {H : Subgroup G} {R : Set G} (hR : IsComplement H R) (h1 : 1 ∈ R)

/-- The correction for the step from the coset of `r` by the signed letter `a`. -/
noncomputable def schreierGenerators : Generators H (R × ι × Bool) where
  val p := ⟨_, hR.mul_inv_toRightFun_mem (p.1.val * P.wordProd [p.2])⟩
  closure_eq_top := by
    apply top_unique
    rw [← closure_mul_image_eq_top hR h1 P.closure_eq_top]
    apply Subgroup.closure_mono
    rintro _ ⟨_, ⟨r, hr, _, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(⟨r, hr⟩, i, true), by simp⟩

/-- Rewriting costs at most one subgroup letter per ambient letter. The final
representative records the right coset, even for a word outside the subgroup. -/
theorem exists_schreier_factor (g : G) :
    ∃ (h : H) (r : R), (P.schreierGenerators hR h1).wordLength h ≤ P.wordLength g ∧
      (h : G) * r.val = g := by
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w using List.reverseRecOn with
  | nil => exact ⟨1, ⟨1, h1⟩, by simp, by simp⟩
  | append_singleton w a ih =>
    obtain ⟨h, r, hh, he⟩ := ih
    let Q := P.schreierGenerators hR h1
    refine ⟨h * Q.val (r, a), hR.toRightFun (r.val * P.wordProd [a]), ?_, ?_⟩
    · have hs : Q.wordLength (Q.val (r, a)) ≤ 1 := by
        simpa using Q.wordLength_wordProd_le [((r, a), true)]
      rw [List.length_append, List.length_singleton]
      exact (Q.wordLength_mul_le _ _).trans (Nat.add_le_add hh hs)
    · rw [wordProd_append, ← he, Subgroup.coe_mul, mul_assoc]
      simp [Q, schreierGenerators, mul_assoc]

/-- For a subgroup element the final representative is the identity. -/
theorem schreier_wordLength_le (h : H) :
    (P.schreierGenerators hR h1).wordLength h ≤ P.wordLength (h : G) := by
  obtain ⟨k, r, hk, he⟩ := P.exists_schreier_factor hR h1 h
  have eq : (k, r) = (h, (⟨1, h1⟩ : R)) :=
    hR.1 (he.trans (mul_one (h : G)).symm)
  have hkh : k = h := congrArg Prod.fst eq
  rwa [hkh] at hk

end Group.Generators
