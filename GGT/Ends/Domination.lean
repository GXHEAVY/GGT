/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Ray

/-!
# Domination of a graph end

**Sources.** Stein and Zamora,
[Lemma 7](https://doi.org/10.1137/100819722), relate domination to finite separators.
See also Bürger and Kurkofka, Part III,
[preprint, proof of Lemma 3.6](https://arxiv.org/pdf/2004.00592#page=12).
We use their component condition (ii) for domination and compare it with
meeting every selected component in a neighbour.
-/

@[expose] public section

open Opposite Set

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {v : V} {e : D.end}

/-- No finite cut sparing v separates it from the end. -/
def DominatesEnd (v : V) (e : D.end) : Prop :=
  ∀ K : Finset V, v ∉ K → v ∈ (e.val (op K)).supp

/-- Meeting every component chosen by an end. -/
def ApproachesEnd (s : Set V) (e : D.end) : Prop :=
  ∀ K : Finset V, ∃ x ∈ s, x ∈ (e.val (op K)).supp

theorem dominatesEnd_iff : DominatesEnd v e ↔ ApproachesEnd (D.neighborSet v) e := by
  classical
  constructor
  · intro h K
    let A := K.erase v
    let B := insert v K
    have hsub : A ⊆ B := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
    let C : D.ComponentCompl B := e.val (op B)
    obtain ⟨x, hx⟩ := C.nonempty
    by_contra hn
    have step (y z : V) (hz : z ∉ (A : Set V)) (a : D.Adj y z) (hy : y ∈ C) :
        z ∈ C := by
      by_cases he : z = v
      · subst z
        exact (hn ⟨y, a.symm, end_subset e (Finset.subset_insert _ _) hy⟩).elim
      have ho : z ∉ (B : Set V) := by
        intro hb
        exact hz (Finset.mem_erase.mpr ⟨he, (Finset.mem_insert.mp hb).resolve_left he⟩)
      exact ComponentCompl.mem_of_adj _ _ hy ho a
    have he := ComponentCompl.eq_of_mem (D := D) (K := (A : Set V)) (fun y ↦ y ∈ C)
      (fun y z hy hz a ↦ propext ⟨step y z hz a, step z y hy a.symm⟩)
      (end_subset e hsub hx) (h A (Finset.notMem_erase _ _))
    exact ComponentCompl.notMem_of_mem (he.mp hx) (Finset.mem_insert_self _ _)
  · intro h K hk
    obtain ⟨x, hx, ha⟩ := h K
    exact ComponentCompl.mem_of_adj _ _ ha hk (show D.Adj v x from hx).symm

theorem not_dominatesEnd [D.LocallyFinite] (v : V) (e : D.end) : ¬ DominatesEnd v e := by
  intro h
  obtain ⟨x, hx, ha⟩ := dominatesEnd_iff.mp h (D.neighborFinset v)
  exact ha.choose ((D.mem_neighborFinset v x).mpr hx)

/-- Some member of a finite family must itself meet every chosen component. -/
theorem approachesEnd_iUnion_iff {ι : Type*} {a : Set ι} (ha : a.Finite) (s : ι → Set V) :
    ApproachesEnd (⋃ i ∈ a, s i) e ↔ ∃ i ∈ a, ApproachesEnd (s i) e := by
  classical
  constructor
  · intro h
    by_contra hn
    have miss (i : a) : ∃ K : Finset V, ∀ x ∈ s i.val, x ∉ (e.val (op K)).supp := by
      have hm : ¬ ApproachesEnd (s i.val) e := fun he ↦ hn ⟨i.val, i.property, he⟩
      unfold ApproachesEnd at hm
      push Not at hm
      exact hm
    choose K hk using miss
    let := ha.fintype
    obtain ⟨x, hx, he⟩ := h (Finset.univ.biUnion K)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact hk ⟨i, hi⟩ x hxi (end_subset e
      (fun _ hz ↦ Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hz⟩) he)
  · rintro ⟨i, hi, h⟩ K
    obtain ⟨x, hx, he⟩ := h K
    exact ⟨x, mem_iUnion₂.mpr ⟨i, hi, hx⟩, he⟩

end SimpleGraph
