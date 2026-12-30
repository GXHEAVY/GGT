/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNNEnds
public import GGT.BassSerre.HNNOneEnd
public import GGT.BassSerre.Splitting
public import GGT.GroupAction.VertexStabilizers
public import GGT.Tree.Median
public import GGT.Ends.ProductRay
public import GGT.Ends.CosetGeometry

/-!
# When is the base of an HNN extension q-normal?

**Sources.** Combine the stabiliser description in
[Yang, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5)
with the finite intersection argument of Martínez-Pedroza and Wise,
[Lemma 2.2](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5).
A finite associated group prevents the base from being q-normal.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension SimpleGraph MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

theorem isQNormal_base_iff : (base φ).IsQNormal ↔ Infinite A := by
  refine ⟨fun h ↦ ?_, fun hi ↦ isQNormal_base φ⟩
  by_contra! hfin
  have ht := isTree φ
  have he := ht.connected.fixed_of_qNormal (invariant φ) (finite_adj_stabilizer φ)
    (ht.isMedianGraph.finite_vertexInterval (vertex φ 1)) h (stabilizer_one φ).ge (t : E)
  exact vertex_ne φ 1 (by simpa [smul_vertex] using he.symm)

theorem oneEnded_iff_of_base (h : Group.OneEnded G) : Group.OneEnded E ↔ Infinite A := by
  refine ⟨?_, fun hi ↦ oneEnded_of_base φ h⟩
  rintro ⟨_, P, he⟩
  by_contra! hfin
  exact (not_subsingleton_iff_nontrivial.mpr (nontrivial_ends φ P))
    (Nat.card_eq_one_iff_unique.mp he).1

/-- Matching all base cosets detects whether the edge group is infinite. -/
theorem infinite_iff_of_base_matches {H ι κ : Type*} [Group H] {C D : Subgroup H}
    (ψ : C ≃* D) (P : Group.Generators E ι) (Q : Group.Generators (HNNExtension H C D ψ) κ)
    [Finite ι] [Finite κ] {f : E → HNNExtension H C D ψ}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base φ) (base ψ) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base φ) (base ψ) x y) :
    Infinite A ↔ Infinite C := by
  rw [← isQNormal_base_iff φ, ← isQNormal_base_iff ψ]
  exact P.qNormal_iff_of_matches Q hf hl hr

/-- For a one-ended source base, no uniform bound over the matched pairs is needed. -/
theorem oneEnded_iff_of_base_matches {H ι κ : Type*} [Group H] {C D : Subgroup H}
    (ψ : C ≃* D) (P : Group.Generators E ι) (Q : Group.Generators (HNNExtension H C D ψ) κ)
    [Finite ι] [Finite κ] {f : E → HNNExtension H C D ψ}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base φ) (base ψ) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base φ) (base ψ) x y)
    (h : Group.OneEnded G) :
    Group.OneEnded E ↔ Group.OneEnded (HNNExtension H C D ψ) := by
  obtain ⟨y, hy⟩ := hl 1
  have hb := (P.oneEnded_iff_of_coset_match Q hf hy).mp
    (h.of_equiv (MonoidHom.ofInjective (of_injective φ)))
  have hh : Group.OneEnded H := hb.of_equiv (MonoidHom.ofInjective (of_injective ψ)).symm
  rw [oneEnded_iff_of_base φ h, oneEnded_iff_of_base ψ hh]
  exact infinite_iff_of_base_matches φ ψ P Q hf hl hr

end BassSerre.HNN
