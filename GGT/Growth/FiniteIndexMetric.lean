/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.QuasiIsometry

/-!
# Geometry of finite-index embeddings

**Source.** Clara Löh, *Geometric Group Theory*,
[Cor. 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116).
The proof here uses Schreier rewriting to bound the inverse on the image and
a finite transversal to bound the distance to the image.
-/

@[expose] public section

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] [Finite ι] [Finite κ]
  (P : Generators G ι) (Q : Generators H κ)

/-- A homomorphism between finitely generated groups with a homomorphic left inverse
is a quasi-isometric embedding. -/
theorem isQuasiIsometricEmbedding_of_leftInverse (f : G →* H) (u : H →* G)
    (hu : Function.LeftInverse u f) : P.IsQuasiIsometricEmbedding Q f := by
  obtain ⟨a, ha, h⟩ := P.exists_wordLength_map_le Q f
  obtain ⟨b, _, k⟩ := Q.exists_wordLength_map_le P u
  let := P.normedGroup
  let := Q.normedGroup
  have hc : 1 ≤ max a b := ha.trans_le (le_max_left _ _)
  refine ⟨↑(max a b), 0, by exact_mod_cast hc, le_rfl, fun x y ↦ ?_⟩
  change (Q.wordLength ((f x)⁻¹ * f y) : ℝ) ≤ ↑(max a b) * (P.wordLength (x⁻¹ * y) : ℝ) + 0 ∧
    (P.wordLength (x⁻¹ * y) : ℝ) ≤ ↑(max a b) * (Q.wordLength ((f x)⁻¹ * f y) : ℝ) + 0
  rw [add_zero, add_zero, ← map_inv, ← map_mul]
  have h' := (h (x⁻¹ * y)).trans (Nat.mul_le_mul_right _ (le_max_left a b))
  have k' := (k (f (x⁻¹ * y))).trans (Nat.mul_le_mul_right _ (le_max_right a b))
  rw [hu _] at k'
  exact_mod_cast And.intro h' k'

/-- An injective homomorphism with finite-index image is a quasi-isometry for
any pair of finite generating families. -/
theorem isQuasiIsometry_of_finiteIndex (f : G →* H) (hf : Function.Injective f)
    [f.range.FiniteIndex] : P.IsQuasiIsometry Q f := by
  obtain ⟨R, hR, h1⟩ := f.range.exists_isComplement_right 1
  have := hR.finite_right.to_subtype
  let e := MonoidHom.ofInjective hf
  let S := Q.schreierGenerators hR h1
  obtain ⟨a, ha, h⟩ := P.exists_wordLength_map_le Q f
  obtain ⟨b, _, hb⟩ := S.exists_wordLength_map_le P e.symm.toMonoidHom
  have k (g : G) : P.wordLength g ≤ b * Q.wordLength (f g) := by
    have hle := (hb (e g)).trans (Nat.mul_le_mul_left b (Q.schreier_wordLength_le hR h1 (e g)))
    simpa [e, MonoidHom.ofInjective_apply] using hle
  obtain ⟨r, hr⟩ := (Set.finite_range fun t : R ↦ Q.wordLength t.val).bddAbove
  refine P.isQuasiIsometry_of_bounds Q f (C := max a b) (R := r)
    (ha.trans_le (le_max_left _ _)) ?_ ?_
  · intro x y
    rw [← map_inv, ← map_mul]
    exact ⟨Nat.le_add_right_of_le ((h _).trans (Nat.mul_le_mul_right _ (le_max_left _ _))),
      Nat.le_add_right_of_le ((k _).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩
  · intro y
    obtain ⟨g, t, _, ht⟩ := Q.exists_schreier_factor hR h1 y
    refine ⟨e.symm g, ?_⟩
    rw [← ht, show f (e.symm g) = g.val from MonoidHom.apply_ofInjective_symm hf g,
      inv_mul_cancel_left]
    exact hr (Set.mem_range_self t)

end Group.Generators
