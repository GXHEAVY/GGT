/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Shortcut
public import GGT.Presentation.Filling
public import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Group

/-!
# Finite presentations from bounded shortcuts

**Sources.** Löh,
[Theorem 6.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178)
and Alonso et al.,
[Theorem 2.16](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=27).
Each shortening step spends one conjugate of a relator. We keep the pair
of words as well as its image in the free group, since free reduction can
erase the place at which the rule applies.
-/

@[expose] public section

namespace Group

variable {G ι : Type*} [Group G] {L : ℕ}

namespace Generators

variable (P : Generators G ι)

/-- All shortening rules with left side of length at most L. -/
def shortRules (L : ℕ) : Set (List (ι × Bool) × List (ι × Bool)) :=
  {p | p.1.length ≤ L ∧ p.2.length < p.1.length ∧ P.wordProd p.1 = P.wordProd p.2}

theorem finite_shortRules [Finite ι] (L : ℕ) : (P.shortRules L).Finite := by
  have h := List.finite_length_le (ι × Bool) L
  apply (h.prod h).subset
  rintro ⟨u, v⟩ ⟨hu, hv, _⟩
  exact ⟨hu, hv.le.trans hu⟩

/-- Turn the replacement of u by v into the relator u v⁻¹. -/
def shortRelators (L : ℕ) : Set (FreeGroup ι) :=
  (fun p ↦ FreeGroup.mk p.1 * (FreeGroup.mk p.2)⁻¹) '' P.shortRules L

theorem finite_shortRelators [Finite ι] (L : ℕ) : (P.shortRelators L).Finite :=
  (P.finite_shortRules L).image _

theorem shortRelators_subset_ker (L : ℕ) :
    P.shortRelators L ⊆ (P.lift.ker : Set (FreeGroup ι)) := by
  rintro _ ⟨⟨u, v⟩, ⟨_, _, he⟩, rfl⟩
  change P.lift (FreeGroup.mk u * (FreeGroup.mk v)⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact he

variable {P}

/-- Each replacement decreases length strictly and costs one conjugate.
The bound uses the length of the original list, including cancellations. -/
theorem HasShortcuts.area (h : P.HasShortcuts L) (w : List (ι × Bool))
    (hw : P.wordProd w = 1) : HasAreaLE (P.shortRelators L) (FreeGroup.mk w) w.length := by
  by_cases he : w = []
  · subst w
    exact HasAreaLE.one _
  obtain ⟨a, u, b, v, hsplit, hu, hv, heq⟩ := h w he hw
  rw [hsplit] at hw ⊢
  have hr : FreeGroup.mk u * (FreeGroup.mk v)⁻¹ ∈ P.shortRelators L :=
    ⟨(u, v), ⟨hu, hv, heq⟩, rfl⟩
  have hw' : P.wordProd (a ++ v ++ b) = 1 := by
    simpa only [wordProd_append, heq] using hw
  have hs := h.area (a ++ v ++ b) hw'
  have hc := (HasAreaLE.conjugate_relator hr (FreeGroup.mk a)).mul hs
  have hmul : FreeGroup.mk a * (FreeGroup.mk u * (FreeGroup.mk v)⁻¹) * (FreeGroup.mk a)⁻¹ *
      FreeGroup.mk (a ++ v ++ b) =
      FreeGroup.mk (a ++ u ++ b) := by
    simp only [← FreeGroup.mul_mk]
    group
  rw [hmul] at hc
  exact hc.mono (by simp only [List.length_append]; omega)
termination_by w.length
decreasing_by rw [hsplit]; simp only [List.length_append]; omega

theorem HasShortcuts.ker_eq (h : P.HasShortcuts L) :
    P.lift.ker = Subgroup.normalClosure (P.shortRelators L) := by
  apply le_antisymm _ (Subgroup.normalClosure_le_normal (P.shortRelators_subset_ker L))
  intro x hx
  obtain ⟨w, rfl⟩ :=
    (show Function.Surjective (@FreeGroup.mk ι) from Quot.mk_surjective) x
  exact (h.area w (MonoidHom.mem_ker.mp hx)).mem_normalClosure

/-- The original generators with the relations obtained from the rules. -/
def HasShortcuts.presentation (h : P.HasShortcuts L) : Presentation G ι where
  toGenerators := P
  rel := P.shortRelators L
  lift_ker_eq_normalClosure := h.ker_eq

theorem HasShortcuts.linear_filling (h : P.HasShortcuts L) :
    h.presentation.HasLinearFilling 1 := by
  intro w hw
  rw [one_mul]
  exact h.area w hw

end Generators

theorem WordHyperbolic.exists_presentation (h : WordHyperbolic G) [Finite ι]
    (P : Generators G ι) :
    ∃ Q : Presentation G ι, Q.toGenerators = P ∧ Q.rel.Finite ∧ Q.HasLinearFilling 1 := by
  obtain ⟨L, hs⟩ := P.exists_shortcuts (P.wordHyperbolic_iff.mp h)
  exact ⟨hs.presentation, rfl, P.finite_shortRelators L, hs.linear_filling⟩

theorem WordHyperbolic.isFinitelyPresented (h : WordHyperbolic G) : IsFinitelyPresented G := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp h.fg
  obtain ⟨Q, _, hf, _⟩ := h.exists_presentation P
  exact Q.isFinitelyPresented hf

end Group
