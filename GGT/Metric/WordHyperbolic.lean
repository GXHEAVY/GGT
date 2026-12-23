/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Hyperbolicity
public import GGT.Growth.QuasiIsometry

/-!
# Word-hyperbolic groups

**Source.** Clara Löh, *Geometric Group Theory*,
[§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174).
We use a product bound on Cayley vertices and quantify over finite
generating families. The bound can change with the generators.
-/

@[expose] public section

namespace Group

open SimpleGraph Metric

variable {G H ι κ : Type*} [Group G] [Group H]

/-- A uniform Gromov product bound in the indicated word metric. -/
def Generators.HasHyperbolicMetric (P : Generators G ι) : Prop :=
  let := P.normedGroup
  ∃ δ, HasGromovProductBound G δ

/-- A group with a finite generating family giving a hyperbolic word metric. -/
def WordHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (P : Generators G (Fin n)), P.HasHyperbolicMetric

theorem WordHyperbolic.fg (h : WordHyperbolic G) : FG G := by
  obtain ⟨_, P, _⟩ := h
  exact P.fg

namespace Generators

variable (P : Generators G ι) (Q : Generators H κ) {f : G → H}

theorem hasHyperbolicMetric_of_embedding (hf : P.IsQuasiIsometricEmbedding Q f)
    (h : Q.HasHyperbolicMetric) : P.HasHyperbolicMetric := by
  have he := P.mulCayley_connected.bound_of_embedding Q.mulCayley_connected (f := f)
  rw [P.mulCayley_vertexMetric, Q.mulCayley_vertexMetric] at he
  exact he hf h

theorem hasHyperbolicMetric_iff_of_quasiIsometry (hf : P.IsQuasiIsometry Q f) :
    P.HasHyperbolicMetric ↔ Q.HasHyperbolicMetric := by
  have he := P.mulCayley_connected.bound_iff_of_quasiIsometry Q.mulCayley_connected (f := f)
  rw [P.mulCayley_vertexMetric, Q.mulCayley_vertexMetric] at he
  exact he hf

variable [Finite ι] [Finite κ]

theorem changeGenerators_hyperbolic (S : Generators G κ) :
    P.HasHyperbolicMetric ↔ S.HasHyperbolicMetric :=
  P.hasHyperbolicMetric_iff_of_quasiIsometry S (P.isQuasiIsometry_id S)

theorem wordHyperbolic_iff : WordHyperbolic G ↔ P.HasHyperbolicMetric := by
  constructor
  · rintro ⟨_, S, h⟩
    exact (P.changeGenerators_hyperbolic S).mpr h
  · intro h
    obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    exact ⟨n, S, (P.changeGenerators_hyperbolic S).mp h⟩

theorem wordHyperbolic_iff_thin :
    WordHyperbolic G ↔ ∃ C, (mulCayley (Set.range P.val)).HasThinTriangles C :=
  P.wordHyperbolic_iff.trans P.exists_bound_iff_thin

theorem wordHyperbolic_of_embedding (hf : P.IsQuasiIsometricEmbedding Q f)
    (h : WordHyperbolic H) : WordHyperbolic G :=
  P.wordHyperbolic_iff.mpr (P.hasHyperbolicMetric_of_embedding Q hf (Q.wordHyperbolic_iff.mp h))

theorem wordHyperbolic_iff_of_quasiIsometry (hf : P.IsQuasiIsometry Q f) :
    WordHyperbolic G ↔ WordHyperbolic H :=
  P.wordHyperbolic_iff.trans ((P.hasHyperbolicMetric_iff_of_quasiIsometry Q hf).trans
    Q.wordHyperbolic_iff.symm)

end Generators

end Group
