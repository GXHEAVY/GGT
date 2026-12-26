/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Transport
public import GGT.Degree.Cosets

/-!
# A nonzero degree map has finite-index image on fundamental groups

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144).
The image cosets separate the local contributions to the pullback. Compactness
gives finite support while transport along loops is transitive on labels.
-/

public section

namespace AlexanderSpanier.Orientation

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  (A : Orientation X n) (B : Orientation Y n) (f : C(X, Y)) (b : X)
  [LocallyPathConnectedSpace X] [T2Space Y]

theorem all_active (g : FundamentalGroup Y (f b)) (h : B.Active f g.toPath)
    (k : FundamentalGroup Y (f b)) : B.Active f k.toPath := by
  obtain ⟨p, he⟩ := mk_surjective (k * g⁻¹).toPath
  have ht := (B.active_path f g.toPath p).mp h
  rw [he] at ht
  change B.Active f (k * g⁻¹ * g).toPath at ht
  rwa [inv_mul_cancel_right] at ht

variable [CompactSpace X] [PathConnectedSpace X]

/-- Only finitely many labels can meet the support of a local representative. -/
theorem finite_support {U : Set Y} (hu : U ∈ B.basis) (hb : f b ∈ U) :
    ∃ s : Finset (Labels f b), ∀ v, pull f (B.rep U) v ≠ 0 →
      ∃! i, i ∈ s ∧ part f b U i (v 0) := by
  obtain ⟨K, hk, hs, he⟩ := B.supported U hu
  have hc : IsCompact (f ⁻¹' K) := (hk.isClosed.preimage f.continuous).isCompact
  have hcov : f ⁻¹' K ⊆ ⋃ i : Labels f b, {x | part f b U i x} :=
    fun _ hx ↦ mem_iUnion.mpr (part_exists (B.simple _ hu).isPathConnected hb (hs hx))
  obtain ⟨s, ht⟩ := hc.elim_finite_subcover _ (part_open (B.isOpen U hu)) hcov
  refine ⟨s, fun v hv ↦ ?_⟩
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (ht (show v 0 ∈ f ⁻¹' K from he (f ∘ v) hv 0))
  exact ⟨i, ⟨hi, hp⟩, fun j hj ↦ part_unique (B.simple _ hu) hj.2 hp⟩

/-- No assumption on the size or generation of either fundamental group. -/
theorem finiteIndex (h : A.degree B f ≠ 0) : (FundamentalGroup.map f b).range.FiniteIndex := by
  obtain ⟨U, hu, hb, _⟩ := B.small (f b) univ Filter.univ_mem
  obtain ⟨s, hs⟩ := B.finite_support f b hu hb
  obtain ⟨i, _, hi⟩ := exists_nonexact_cut s (part f b U) (A.nonexact_rep B f h hu) hs
  have ha : B.Active f i.out.toPath := ⟨U, hu, hb, hi⟩
  have hall : ∀ j : Labels f b, j ∈ s := by
    intro j
    by_contra hn
    have hj := (B.active_iff f j.out.toPath hu hb).mp (B.all_active f b _ ha _)
    apply hj
    have hz : cut (part f b U j) (pull f (B.rep U)) = 0 := by
      classical
      funext v
      by_cases hv : pull f (B.rep U) v = 0
      · simp [cut_apply, hv]
      obtain ⟨k, ⟨hk, ht⟩, _⟩ := hs v hv
      have he : ¬ part f b U j (v 0) := fun hh ↦ hn (part_unique (B.simple _ hu) ht hh ▸ hk)
      simp [cut_apply, he]
    change Exact (cut (part f b U j) (pull f (B.rep U)))
    rw [hz]
    exact exact_zero
  have : Finite (Labels f b) := Set.finite_univ_iff.mp
    (s.finite_toSet.subset fun j _ ↦ hall j)
  exact Subgroup.finiteIndex_of_finite_quotient

end AlexanderSpanier.Orientation
