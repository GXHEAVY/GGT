/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RipsComplex
public import GGT.GroupAction.FiniteSubgroups
public import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Rips faces under left translation

**Sources.** Druţu and Kapovich,
[Exercise 9.27(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=317).
Compare Meintrup and Schick,
[Definitions 3–4](https://nyjm.albany.edu/j/2002/8-1.pdf#page=2) and
[proof of Proposition 7](https://nyjm.albany.edu/j/2002/8-1.pdf#page=4).
For the centre argument see Hensel, Osajda and Przytycki,
[proof of Lemma 12.1](https://msp.org/gt/2014/18-4/gt-v18-n4-p05-p.pdf#page=45)
using thin triangles. We use the four-point bound, the original faces
and their setwise stabilisers. No geometric realisation is assumed.
-/

@[expose] public section

namespace Group.Generators

open Metric MulAction Set SimpleGraph NNReal
open scoped Pointwise

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- The Rips complex of a specified word metric. -/
noncomputable def wordRips (r : ℝ≥0) : AbstractSimplicialComplex G :=
  let := P.normedGroup
  ripsComplex G r

variable {r : ℝ≥0} {s : Finset G}

theorem mem_wordRips :
    s ∈ P.wordRips r ↔
      s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, (P.wordLength (x⁻¹ * y) : ℝ) ≤ r := Iff.rfl

variable [DecidableEq G]

/-- Left translation preserves every scale. -/
theorem smul_mem_wordRips (g : G) (hs : s ∈ P.wordRips r) : g • s ∈ P.wordRips r := by
  rw [mem_wordRips] at hs ⊢
  refine ⟨hs.1.image _, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_smul_finset.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.mp hy
  simpa [mul_assoc] using hs.2 a ha b hb

/-- At a fixed scale there are only finitely many face orbits. -/
theorem finite_wordRips_orbits [Finite ι] (r : ℝ≥0) :
    (Quotient.mk (orbitRel G (Finset G)) '' (P.wordRips r).faces).Finite := by
  let B := {x | P.wordLength x ≤ ⌈(r : ℝ)⌉₊}
  have hB : B.Finite := P.finite_wordBall _
  have hf : {t : Finset G | (t : Set G) ⊆ B}.Finite :=
    hB.powerset.preimage Finset.coe_injective.injOn
  apply (hf.image (Quotient.mk (orbitRel G (Finset G)))).subset
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, hx⟩ := (P.mem_wordRips.mp ht).1
  refine ⟨x⁻¹ • t, ?_, Quotient.sound (orbitRel_apply.mpr ⟨x⁻¹, rfl⟩)⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_smul_finset.mp hy
  change P.wordLength (x⁻¹ * z) ≤ ⌈(r : ℝ)⌉₊
  exact_mod_cast ((P.mem_wordRips.mp ht).2 x hx z hz).trans (Nat.le_ceil _)

/-- Stabilising a face as a set allows permutations of its vertices. -/
theorem finite_wordRips_stabilizer (hs : s ∈ P.wordRips r) : Finite (stabilizer G s) := by
  rw [← stabilizer_coe_finset]
  exact stabilizer_finite (P.mem_wordRips.mp hs).1 s.finite_toSet

/-- An orbit of small diameter realises the subgroup exactly. -/
theorem finite_iff_wordRips_stabilizer {δ : ℝ}
    (h : let := P.normedGroup; HasGromovProductBound G δ) (hr : 4 * δ + 1 ≤ (r : ℝ))
    (H : Subgroup G) :
    Finite H ↔ ∃ s ∈ P.wordRips r, stabilizer G s = H := by
  constructor
  · intro hH
    obtain ⟨g, hg⟩ := P.conjugate_finite_subgroup h H
    let x := g⁻¹
    have hf : (orbit H x).Finite := finite_range _
    have he : stabilizer G (orbit H x) = H :=
      stabilizer_orbit_eq (by rw [IsCancelSMul.stabilizer_eq_bot]; exact bot_le)
    refine ⟨hf.toFinset, P.mem_wordRips.mpr ?_, ?_⟩
    · refine ⟨⟨x, hf.mem_toFinset.mpr (mem_orbit_self x)⟩, fun a ha b hb ↦ ?_⟩
      obtain ⟨i, rfl⟩ := hf.mem_toFinset.mp ha
      obtain ⟨j, rfl⟩ := hf.mem_toFinset.mp hb
      change (P.wordLength ((i.val * g⁻¹)⁻¹ * (j.val * g⁻¹)) : ℝ) ≤ r
      simpa [mul_assoc] using
        (hg (i.val⁻¹ * j.val) (H.mul_mem (H.inv_mem i.property) j.property)).trans hr
    · rwa [← stabilizer_coe_finset, hf.coe_toFinset]
  · rintro ⟨s, hs, rfl⟩
    exact P.finite_wordRips_stabilizer hs

end Group.Generators
