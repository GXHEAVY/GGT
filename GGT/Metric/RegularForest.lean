/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Combinatorics.ForestMatching
public import GGT.Metric.BoundedFibres
public import GGT.Tree.Expansion

/-!
# Nonamenability and spanning forests of prescribed degree

**Source.** F. M. Schneider, [Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4).
This is the metric case of the coarse-space theorem. The edges have bounded
length in the original space. No connectivity assumption is needed.
-/

public section

open Function SimpleGraph

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The forest comes with an edge labelling. Each label is a perfect matching. -/
theorem HasDoublingCondition.exists_forest_matchings (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) (d : ℕ) :
    ∃ (r : ℕ) (D : SimpleGraph X) (m : Fin d → X → X), D.IsAcyclic ∧
      (∀ x y, D.Adj x y → dist x y ≤ r) ∧ (∀ i, Involutive (m i)) ∧
      (∀ x, Injective (fun i ↦ m i x)) ∧ ∀ x y, D.Adj x y ↔ ∃ i, m i x = y := by
  obtain ⟨r, e, he⟩ := h.exists_equiv_copies hx (Nat.succ_pos d)
  let f := fun x ↦ (e.symm x).2
  have hf (x : X) : dist (f x) x ≤ r := by
    have ha := (he (e.symm x)).2
    rwa [e.apply_symm_apply] at ha
  obtain ⟨u, hu, hp⟩ := exists_nonperiodic_children f e (by simp [f])
  obtain ⟨m, hm, hi, ha⟩ := exists_parent_matchings f hu hp
  let D : SimpleGraph X :=
    { Adj := fun x y ↦ ∃ i, m i x = y
      symm := ⟨by
        rintro x _ ⟨i, rfl⟩
        exact ⟨i, hm i x⟩⟩
      loopless := ⟨by
        rintro x ⟨i, he⟩
        exact (ha i x).ne he.symm⟩ }
  have hsub : D ≤ parentForest f := by
    rintro x _ ⟨i, rfl⟩
    exact ha i x
  refine ⟨r, D, m, (isAcyclic_parentForest f).anti hsub, ?_, hm, hi, fun _ _ ↦ Iff.rfl⟩
  intro x y hxy
  rcases hsub hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (dist_comm _ _).trans_le (hf x)
  · exact hf y

/-- All vertices are retained, including in the cases of degree zero, one and two. -/
theorem HasDoublingCondition.exists_regular_forest (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) (d : ℕ) :
    ∃ (r : ℕ) (D : SimpleGraph X) (_ : D.LocallyFinite), D.IsAcyclic ∧
      D.IsRegularOfDegree d ∧ ∀ x y, D.Adj x y → dist x y ≤ r := by
  obtain ⟨r, D, m, ht, hr, _, hi, ha⟩ := h.exists_forest_matchings hx d
  have he (x : X) : D.neighborSet x = Set.range (fun i ↦ m i x) := Set.ext (ha x)
  have hfin (x : X) : (D.neighborSet x).Finite := he x ▸ Set.finite_range _
  refine ⟨r, D, fun x ↦ (hfin x).fintype, ht, fun x ↦ ?_, hr⟩
  rw [← D.ncard_neighborSet, he, Set.ncard_range_of_injective (hi x), Nat.card_fin]

/-- A forest with degree at least three gives doubling in a single step. -/
theorem hasDoublingCondition_of_forest {D : SimpleGraph X} [D.LocallyFinite]
    (ht : D.IsAcyclic) (hd : ∀ x, 3 ≤ D.degree x) {r : ℕ}
    (hr : ∀ x y, D.Adj x y → dist x y ≤ r) : HasDoublingCondition X := by
  classical
  refine ⟨r, fun s ↦ ?_⟩
  have hf (x : X) : (D.neighborSet x).Finite := Set.toFinite _
  have hb := finite_externalBoundary hf s.finite_toSet
  have hl := ht.mul_ncard_le_externalBoundary hf (k := 1)
    (fun x ↦ by rw [D.ncard_neighborSet]; exact hd x) s.finite_toSet
  let T := s.finite_toSet.union hb
  refine ⟨T.toFinset, ?_, fun y hy ↦ ?_⟩
  · have hdis : Disjoint (s : Set X) (D.externalBoundary s) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ (mem_externalBoundary.mp hy).2 hx
    rw [← Set.ncard_eq_toFinset_card _ T, Set.ncard_union_eq hdis s.finite_toSet hb]
    rw [Set.ncard_coe_finset] at hl ⊢
    omega
  · rcases T.mem_toFinset.mp hy with hs | hs
    · exact ⟨y, hs, by simp⟩
    obtain ⟨⟨x, hx, hxy⟩, _⟩ := mem_externalBoundary.mp hs
    exact ⟨x, hx, hr x y hxy⟩

theorem hasDoublingCondition_iff_regular_forest (hx : UniformlyLocallyFinite X)
    {d : ℕ} (hd : 3 ≤ d) :
    HasDoublingCondition X ↔ ∃ (r : ℕ) (D : SimpleGraph X) (_ : D.LocallyFinite),
      D.IsAcyclic ∧ D.IsRegularOfDegree d ∧ ∀ x y, D.Adj x y → dist x y ≤ r := by
  refine ⟨fun h ↦ h.exists_regular_forest hx d, ?_⟩
  rintro ⟨r, D, hfin, ht, he, hr⟩
  exact hasDoublingCondition_of_forest ht (fun x ↦ hd.trans_eq (he x).symm) hr

end Metric
