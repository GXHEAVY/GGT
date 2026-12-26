/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Type
public import GGT.Grigorchuk.Intermediate

/-!
# Applications of the order on growth types

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definitions 5.2.1 and 5.2.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137)
and [Theorem 5.2.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141).
-/

open GrowthFunction Group NNReal

example {f g h : GrowthFunction} (hfg : f.DominatedBy g) (hgh : g.DominatedBy h) :
    f.type ≤ h.type := type_le_iff.mpr (hfg.trans hgh)

example {t : GrowthType} (a : ℝ≥0) (h : t ≤ (monomial a).type) :
    ∃ d : ℕ, t ≤ (monomial d).type :=
  (GrowthType.isPolynomial_iff _).mp ⟨a, h⟩

example : exponential.type.IsExponential := rfl

example {G H : Type*} [Group G] [Group H] [FG G] [FG H] (h : QuasiIsometric G H) :
    growthType G = growthType H := by
  obtain ⟨_, _, P, Q, _, hf⟩ := h
  rw [P.growthType_eq, Q.growthType_eq, step_type_eq_iff]
  exact P.growthEquiv_of_quasiIsometry Q hf

example : GeometricProperty (fun G ↦ (growthType G).IsIntermediate) := by
  intro G H _ _ _ _ h
  change (growthType G).IsIntermediate → (growthType H).IsIntermediate
  rw [growthType_invariant G H h]
  exact id

open Grigorchuk in
example : let := letterGenerators.fg
          (growthType G).IsIntermediate := by
  let := letterGenerators.fg
  change (growthType G).IsIntermediate
  rw [letterGenerators.growthType_eq]
  exact intermediate_letterGenerators.isIntermediate letterGenerators.wordGrowth_mono
    letterGenerators.wordGrowth_pos
