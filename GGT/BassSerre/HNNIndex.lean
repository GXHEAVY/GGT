/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.BassSerre.HNNEnds
public import GGT.Ends.CommensuratorMap

/-!
# Which HNN bases are commensurated?

**Sources.** [Yang, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5),
identifies the two families of neighbours. Compare Conner and Mihalik,
[Lemma 3.9](https://cdn.vanderbilt.edu/t2-my/my-prd/wp-content/uploads/sites/3054/2019/01/Commensurated2.pdf#page=13),
for the ascending case. We test each index using the corresponding neighbour.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension MulAction Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

theorem comap_stabilizer_forward :
    (stabilizer E (vertex φ t)).comap of = B := by
  ext a
  rw [mem_comap, mem_stabilizer_iff, smul_vertex, eq_comm]
  simpa [out, Subtype.ext_iff] using out_eq φ 1 1 a

theorem comap_stabilizer_backward :
    (stabilizer E (vertex φ t⁻¹)).comap of = A := by
  ext a
  rw [mem_comap, mem_stabilizer_iff, smul_vertex, eq_comm]
  simpa [back, Subtype.ext_iff] using back_eq φ 1 1 a

theorem relIndex_base (g : E) :
    (MulAut.conj g • base φ).relIndex (base φ) =
      ((stabilizer E (vertex φ g)).comap of).index := by
  rw [← relIndex_top_right, relIndex_comap, Subgroup.map_top, stabilizer_vertex]
  rfl

theorem relIndex_forward :
    (MulAut.conj (t : E) • base φ).relIndex (base φ) = B.index := by
  rw [relIndex_base, comap_stabilizer_forward]

theorem relIndex_reverse :
    (base φ).relIndex (MulAut.conj (t : E) • base φ) = A.index := by
  rw [← relIndex_pointwise_smul (MulAut.conj (t : E))⁻¹, inv_smul_smul,
    ← map_inv, relIndex_base, comap_stabilizer_backward]

theorem finiteRelIndex_forward_iff :
    (MulAut.conj (t : E) • base φ).IsFiniteRelIndex (base φ) ↔ Finite (G ⧸ B) := by
  rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_forward,
    ← finiteIndex_iff_finite_quotient, finiteIndex_iff]

theorem finiteRelIndex_reverse_iff :
    (base φ).IsFiniteRelIndex (MulAut.conj (t : E) • base φ) ↔ Finite (G ⧸ A) := by
  rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_reverse,
    ← finiteIndex_iff_finite_quotient, finiteIndex_iff]

theorem commensurator_base_iff :
    Commensurable.commensurator (base φ) = ⊤ ↔ Finite (G ⧸ A) ∧ Finite (G ⧸ B) := by
  constructor
  · intro h
    have aux (g : E) := (Commensurable.commensurator_mem_iff (base φ) g).mp (by rw [h]; trivial)
    exact ⟨(finiteRelIndex_reverse_iff φ).mp (aux t).2,
      (finiteRelIndex_forward_iff φ).mp (aux t).1⟩
  rintro ⟨_, _⟩
  exact commensurator_base φ

theorem indices_iff_of_base_matches {H ι κ : Type*} [Group H] {C D : Subgroup H}
    (ψ : C ≃* D) (P : Group.Generators E ι) (Q : Group.Generators (HNNExtension H C D ψ) κ)
    [Finite ι] [Finite κ] {f : E → HNNExtension H C D ψ}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base φ) (base ψ) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base φ) (base ψ) x y) :
    Finite (G ⧸ A) ∧ Finite (G ⧸ B) ↔ Finite (H ⧸ C) ∧ Finite (H ⧸ D) := by
  rw [← commensurator_base_iff φ, ← commensurator_base_iff ψ]
  exact P.commensurator_eq_top_iff_of_matches Q hf hl hr

/-- Matching just the two ends of the oriented standard edge tests the two indices separately. -/
theorem indices_iff_of_edge_matches {H ι κ : Type*} [Group H] {C D : Subgroup H}
    (ψ : C ≃* D) (P : Group.Generators E ι) (Q : Group.Generators (HNNExtension H C D ψ) κ)
    [Finite ι] [Finite κ] {f : E → HNNExtension H C D ψ}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (h₀ : Q.MatchesCosets f (base φ) (base ψ) 1 1)
    (h₁ : Q.MatchesCosets f (base φ) (base ψ) t t) :
    (Finite (G ⧸ A) ↔ Finite (H ⧸ C)) ∧ (Finite (G ⧸ B) ↔ Finite (H ⧸ D)) := by
  rw [← finiteRelIndex_forward_iff φ, ← finiteRelIndex_forward_iff ψ,
    ← finiteRelIndex_reverse_iff φ, ← finiteRelIndex_reverse_iff ψ]
  constructor
  · simpa using P.finiteRelIndex_iff_of_matches Q hf h₁ h₀
  · simpa using P.finiteRelIndex_iff_of_matches Q hf h₀ h₁

end BassSerre.HNN
