/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.Contraction
import GGT.Ends.WallEnd
import GGT.Ends.CubeEnd

/-!
# Domination tests before and after contraction

**Source.** Bürger and Kurkofka, Part III,
[preprint Lemma 3.6](https://arxiv.org/pdf/2004.00592#page=12).
Check a dominating vertex, a missed boundary choice and the finite-branch criterion.
-/

open SimpleGraph SimpleGraph.WallDual FiniteSupportCube

example (e : (graph ℕ).end) (x : Finset ℕ) : DominatesEnd x e :=
  fun _ hx ↦ mem_component _ hx

example (e : (graph ℕ).end) :
    ¬ ∀ s, ApproachesEnd s e →
      ∃ b : Choice ℕ, b.toEnd (walls ℕ) (median ℕ) = e ∧ b.Adherent s := by
  rw [← Boundary.undominated_iff]
  exact fun h ↦ h ∅ (fun _ hx ↦ mem_component _ hx)

example (e : (graph ℕ).end) :
    ApproachesEnd (singletons ℕ) e ∧ ¬ ∃ b : Choice ℕ, b.Adherent (singletons ℕ) := by
  refine ⟨singleton_in_component e, ?_⟩
  rintro ⟨b, h⟩
  obtain ⟨F, hf⟩ := misses_some_sector b
  obtain ⟨x, hx, ha⟩ := h F
  exact hf ⟨x, ha, .base hx⟩

example {V U : Type*} {D : SimpleGraph V} {E : SimpleGraph U} {f : V → U}
    (h : D.IsFiniteContraction E f) :
    ∃ F : D.end ≃ E.end, ∀ e, (∀ v, ¬ DominatesEnd v e) ↔
      ∀ u, ¬ DominatesEnd u (F e) := by
  obtain ⟨F, hf⟩ := h.ends_equiv
  refine ⟨F, fun e ↦ ?_⟩
  simpa only [not_exists] using not_congr (h.dominated_iff (hf e)).symm
