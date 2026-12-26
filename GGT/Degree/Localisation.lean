/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Cochain
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Restricting a pullback to one family of sheets

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
uses a lift through a covering. Instead we separate the local cochain
contributions using predicates that are locally constant over a chart.
-/

@[expose] public section

namespace AlexanderSpanier

open Set Topology

variable {X Y : Type*} {n : ℕ}

theorem cut_ext {P Q : X → Prop} {a : Cochain X (n + 1)}
    (h : ∀ v, a v ≠ 0 → (P (v 0) ↔ Q (v 0))) : cut P a = cut Q a := by
  classical
  funext v
  by_cases ha : a v = 0
  · simp [cut_apply, ha]
  · simp [cut_apply, h v ha]

theorem δ_cut (b : Cochain X n) (P : X → Prop) (v : Fin (n + 1) → X)
    (h : ∀ i : Fin (n + 1), b (v ∘ i.succAbove) ≠ 0 →
      ∀ j, P (v (i.succAbove j)) ↔ P (v 0)) :
    δ (cut P b) v = cut P (δ b) v := by
  classical
  cases n with
  | zero => simp [δ, cut_apply]
  | succ k =>
    rw [cut_apply]
    have he (i : Fin (k + 2)) :
        cut P b (v ∘ i.succAbove) = if P (v 0) then b (v ∘ i.succAbove) else 0 := by
      by_cases hb : b (v ∘ i.succAbove) = 0
      · simp [cut_apply, hb]
      · simp [cut_apply, h i hb]
    by_cases hp : P (v 0) <;> simp [δ, he, hp]

variable [TopologicalSpace X] [TopologicalSpace Y] {U : Set Y}

/-- The selection predicate need only be locally constant above U. -/
def LocallyDecided (P : X → Prop) (f : X → Y) (U : Set Y) : Prop :=
  ∀ x, f x ∈ U → ∃ V ∈ 𝓝 x, ∀ z ∈ V, P z ↔ P x

theorem ExactIn.cut_pull [T2Space Y] {f : X → Y} (hf : Continuous f) {P : X → Prop}
    (hp : LocallyDecided P f U) {a : Cochain Y (n + 1)} (ha : ExactIn U a) :
    Exact (cut P (pull f a)) := by
  classical
  obtain ⟨b, ⟨K, hk, hu, hb⟩, he⟩ := ha
  refine ⟨cut P (pull f b), fun x ↦ ?_⟩
  obtain ⟨W, hw, hW⟩ := he (f x)
  have hloc : ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, f y ∈ K → (P y ↔ P z) := by
    by_cases hx : f x ∈ U
    · obtain ⟨V, hv, hV⟩ := hp x hx
      exact ⟨V, hv, fun y hy z hz _ ↦ (hV y hy).trans (hV z hz).symm⟩
    · exact ⟨f ⁻¹' Kᶜ, hf.continuousAt (hk.isClosed.isOpen_compl.mem_nhds
        (show f x ∈ Kᶜ from fun h ↦ hx (hu h))), fun _ hy _ _ h ↦ (hy h).elim⟩
  obtain ⟨V, hv, hV⟩ := hloc
  refine ⟨V ∩ f ⁻¹' W, Filter.inter_mem hv (hf.continuousAt hw), fun v ht ↦ ?_⟩
  rw [δ_cut _ _ _ (fun i hi j ↦ hV _ (ht _).1 _ (ht _).1 (hb _ hi j)), δ_pull,
    cut_apply, cut_apply]
  unfold pull
  rw [hW (f ∘ v) (fun i ↦ (ht i).2)]

/-- A finite disjoint partition on the support detects nonvanishing. -/
theorem exists_nonexact_cut {ι : Type*} (s : Finset ι) (P : ι → X → Prop)
    {a : Cochain X (n + 1)} (ha : ¬ Exact a)
    (hp : ∀ v, a v ≠ 0 → ∃! i, i ∈ s ∧ P i (v 0)) :
    ∃ i ∈ s, ¬ Exact (cut (P i) a) := by
  classical
  have he : ∑ i ∈ s, cut (P i) a = a := by
    funext v
    rw [Finset.sum_apply]
    by_cases hv : a v = 0
    · simp [cut_apply, hv]
    obtain ⟨i, ⟨hi, hpi⟩, hu⟩ := hp v hv
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [cut_apply, hpi]
    · intro j hj hne
      have hn : ¬ P j (v 0) := fun h ↦ hne (hu j ⟨hj, h⟩)
      simp [cut_apply, hn]
  by_contra! hn
  exact ha (he ▸ exact_sum s (fun i ↦ cut (P i) a) hn)

end AlexanderSpanier
