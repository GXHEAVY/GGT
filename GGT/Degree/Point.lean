/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Degree.Orientation

/-!
# The positive orientation of a point

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144).
In dimension zero the constant function one represents the orientation
class of a positively oriented point.
-/

@[expose] public section

namespace AlexanderSpanier.Orientation

open Set Topology

noncomputable def point (X : Type*) [TopologicalSpace X] [Unique X] : Orientation X 0 where
  top := fun _ ↦ 1
  closed := by
    refine fun _ ↦ ⟨univ, Filter.univ_mem, fun v _ ↦ ?_⟩
    simp [δ, Fin.sum_univ_succ]
  generator := by
    intro a _
    let v : Fin 1 → X := fun _ ↦ default
    refine ⟨a v, ?_, fun d hd ↦ ?_⟩
    · refine ⟨0, fun _ ↦ ⟨univ, Filter.univ_mem, fun w _ ↦ ?_⟩⟩
      rw [Subsingleton.elim w v]
      simp
    · obtain ⟨b, hb⟩ := hd
      obtain ⟨U, hu, he⟩ := hb default
      have h := he v (fun _ ↦ mem_of_mem_nhds hu)
      simp [δ, sub_eq_zero] at h
      exact h.symm
  basis := {univ}
  isOpen := by rintro U rfl; exact isOpen_univ
  simple := by
    rintro U rfl
    have : Nonempty (univ : Set X) := ⟨⟨default, trivial⟩⟩
    unfold IsSimplyConnected
    infer_instance
  small x W hw := ⟨univ, rfl, trivial, fun y _ ↦
    Subsingleton.elim x y ▸ mem_of_mem_nhds hw⟩
  rep := fun _ _ ↦ 1
  supported := by
    rintro U rfl
    exact ⟨univ, isCompact_univ, Subset.rfl, fun _ _ _ ↦ trivial⟩
  global := by
    intro U _
    rw [sub_self]
    exact exact_zero
  compatible := by
    rintro U rfl V _ _
    refine ⟨0, ⟨univ, isCompact_univ, Subset.rfl, fun _ _ _ ↦ trivial⟩, ?_⟩
    rw [sub_self, δ_zero]
    exact fun _ ↦ ⟨univ, Filter.univ_mem, fun _ _ ↦ rfl⟩

end AlexanderSpanier.Orientation
