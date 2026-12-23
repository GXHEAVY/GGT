/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Combinatorics.Bridge
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fin.SuccPred

/-!
# Removing periodic edges of a function

**Source.** F. M. Schneider, [Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4).
We discard every arrow out of a periodic point. Starting with one extra
preimage per point leaves enough choices after this deletion.
-/

@[expose] public section

namespace SimpleGraph

open Function

variable {X : Type*} (f : X → X)

/-- Join a nonperiodic vertex to its parent. Keep all vertices, including periodic ones. -/
def parentForest : SimpleGraph X where
  Adj x y := (x ∉ periodicPts f ∧ f x = y) ∨ (y ∉ periodicPts f ∧ f y = x)
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;> exact h.1 (mk_mem_periodicPts Nat.one_pos h.2)⟩

private theorem parent_bridge (x : X) (hx : x ∉ periodicPts f) :
    (parentForest f).IsBridge s(x, f x) := by
  let c (z : X) := ∃ n : ℕ, f^[n] z = x
  have he : c x ≠ c (f x) := by
    intro h
    obtain ⟨n, hn⟩ := (iff_of_eq h).mp ⟨0, rfl⟩
    exact hx (mk_mem_periodicPts (Nat.succ_pos n) hn)
  have hc (z : X) (h : c z ≠ c (f z)) : z = x := by
    by_contra hn
    apply h
    apply propext
    constructor
    · rintro ⟨_ | n, h'⟩
      · exact (hn h').elim
      exact ⟨n, h'⟩
    · rintro ⟨n, h'⟩
      exact ⟨n + 1, h'⟩
  apply isBridge_of_labelling c he
  rintro u v (⟨_, rfl⟩ | ⟨_, rfl⟩) huv
  · rw [hc u huv]
  · rw [hc v (Ne.symm huv), Sym2.eq_swap]

theorem isAcyclic_parentForest : (parentForest f).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
  · exact parent_bridge f _ hu
  · rw [Sym2.eq_swap]
    exact parent_bridge f _ hv

/-- Among the children of a vertex at most one can be periodic. -/
theorem exists_nonperiodic_children {d : ℕ} (e : Fin (d + 1) × X ≃ X)
    (hf : ∀ p, f (e p) = p.2) :
    ∃ u : Fin d × X → X, Injective u ∧ ∀ p, u p ∉ periodicPts f ∧ f (u p) = p.2 := by
  classical
  have aux (x : X) : ∃ j : Fin (d + 1), ∀ i : Fin d, e (j.succAbove i, x) ∉ periodicPts f := by
    by_cases h : ∃ j, e (j, x) ∈ periodicPts f
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun i hi ↦ Fin.succAbove_ne j i ?_⟩
      have he := (bijOn_periodicPts f).injOn hi hj ((hf _).trans (hf (j, x)).symm)
      exact congrArg Prod.fst (e.injective he)
    exact ⟨0, fun i hi ↦ h ⟨_, hi⟩⟩
  choose j hj using aux
  refine ⟨fun p ↦ e ((j p.2).succAbove p.1, p.2), ?_, fun p ↦ ⟨hj _ _, hf _⟩⟩
  rintro ⟨i, x⟩ ⟨k, y⟩ he
  have hxy : x = y := congrArg Prod.snd (e.injective he)
  subst y
  exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst (e.injective he))) rfl

end SimpleGraph
