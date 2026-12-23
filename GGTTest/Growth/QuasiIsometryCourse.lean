/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Bilipschitz
public import GGT.FreeGroup.Growth
public import GGT.Growth.Linear
public import GGT.Grigorchuk.Intermediate
public import Mathlib.CategoryTheory.Iso

/-!
# Applications of quasi-isometry and growth comparison

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Chapter 4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=91)
and [§§5.1–5.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=134).
These examples use the public results with arbitrary finite generating families.
-/

open Group Metric
open scoped NNReal

variable {G H ι κ : Type*} [Group G] [Group H]
  (P : Generators G ι) (Q : Generators H κ)

-- Proposition 4.2.9
example (e : G ≃ H) (he : P.IsQuasiIsometry Q e) :
    let := P.normedGroup
    let := Q.normedGroup
    ∃ K L : ℝ≥0, LipschitzWith K e ∧ AntilipschitzWith L e := by
  let := P.normedGroup
  let := Q.normedGroup
  exact QuasiIsometricEmbedding.bilipschitz_of_injective (f := e) he.1 e.injective
    zero_lt_one zero_lt_one P.one_le_dist_of_ne Q.one_le_dist_of_ne

variable [Finite ι] [Finite κ]

-- Theorem 4.2.14. Virtual Z excludes finite virtually cyclic groups.
example : (∃ f : G → Multiplicative ℤ, P.IsQuasiIsometry Int.unitStep f) ↔
    Infinite G ∧ IsVirtuallyCyclic G := by
  constructor
  · rintro ⟨f, hf⟩
    apply P.linear_iff_infinite_virtuallyCyclic.mp
    apply (P.polynomialGrowth_iff_of_quasiIsometry Int.unitStep (f := f) hf 1).mpr
    exact Int.unitStep.linear_iff_two_ends.mpr
      (Int.unitStep_geodesic.card_ends Multiplicative.ofAdd.surjective)
  · rintro ⟨hi, hv⟩
    obtain ⟨f, hinj, hindex⟩ := IsVirtuallyCyclic.exists_int_embedding (G := G)
    exact (Int.unitStep.isQuasiIsometry_of_finiteIndex P f hinj).exists_inverse

-- Corollary 4.4.5
example [FG G] (K : Subgroup G) [K.FiniteIndex] : FG K := inferInstance

-- Proposition 4.6.8
open CategoryTheory in
example {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (X Y : C)
    (h : IsEmpty (F.obj X ≅ F.obj Y)) : IsEmpty (X ≅ Y) :=
  ⟨fun i ↦ h.false (F.mapIso i)⟩

-- Proposition 5.1.3
example [Infinite G] : StrictMono P.wordGrowth := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨x, hx⟩ := P.exists_wordLength_eq (n + 1)
  have h := (Set.ncard_pos (P.finite_wordSphere (n + 1))).mpr ⟨x, hx⟩
  rw [P.ncard_wordSphere_succ] at h
  omega

example (n m : ℕ) : P.wordGrowth (n + m) ≤ P.wordGrowth n * P.wordGrowth m :=
  P.wordGrowth_add_le n m

example (n : ℕ) : P.wordGrowth n ≤ (FreeGroup.standardGenerators ι).wordGrowth n :=
  P.wordGrowth_le_freeGroup n

-- Proposition 5.2.4 and Corollary 5.2.6
example (f : G → H) (hf : P.IsQuasiIsometry Q f) : GrowthEquiv P.wordGrowth Q.wordGrowth :=
  P.growthEquiv_of_quasiIsometry Q (f := f) hf

-- Theorem 5.2.10
example : FG Grigorchuk.G ∧ HasIntermediateGrowth Grigorchuk.letterGenerators.wordGrowth :=
  ⟨Grigorchuk.letterGenerators.fg, Grigorchuk.intermediate_letterGenerators⟩

-- Proposition 5.2.11
example (f : G →* H) (hf : Function.Injective f) : GrowthLE P.wordGrowth Q.wordGrowth := by
  obtain ⟨C, hc, h⟩ := Q.wordGrowth_le_of_injective P f hf
  apply GrowthLE.of_bound Q.wordGrowth_mono (M := 1) (A := C) (B := 0) hc
  simpa using h
