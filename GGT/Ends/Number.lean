/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Diagonal
public import GGT.Ends.QuasiIsometry

/-!
# Counting ends by finite cuts

**Sources.** Lyons and Peres,
[p. 242, text and Exercise 7.4](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259)
give the numerical definition and ask about invariance. Cameron's April 2001 draft,
[§9, p. 15](https://vlsicad.eecs.umich.edu/BK/SAUCY/papers/Cameron2001.pdf#page=15),
compares it with ray ends. Compare Druţu and Kapovich,
[Definition 9.3](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308) and
[Exercise 9.16](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=313)
for compact cuts. We use compatible choices at finite vertex cuts and
collapse all infinite cardinalities to infinity.
-/

@[expose] public section

open Opposite Set

namespace SimpleGraph

variable {V W ι : Type*} {D : SimpleGraph V} {E : SimpleGraph W}

/-- The supremum of infinite component counts over finite vertex cuts. -/
noncomputable def endNumber (D : SimpleGraph V) : ℕ∞ :=
  ⨆ K : Finset V, {C : D.ComponentCompl K | C.supp.Infinite}.encard

/-- A single finite cut distinguishes any finite family of distinct ends. -/
theorem exists_cut_injective [Finite ι] {e : ι → D.end} (he : Function.Injective e) :
    ∃ K : Finset V, Function.Injective (fun i ↦ (e i).val (op K)) := by
  classical
  have sep (p : ι × ι) : ∃ K : Finset V, (e p.1).val (op K) = (e p.2).val (op K) → p.1 = p.2 := by
    by_cases h : p.1 = p.2
    · exact ⟨∅, fun _ ↦ h⟩
    obtain ⟨K, hk⟩ := exists_disjoint_components (he.ne h)
    obtain ⟨v, hv⟩ := ((e p.1).val (op K)).nonempty
    exact ⟨K, fun eq ↦ (Set.disjoint_left.mp hk hv (eq ▸ hv)).elim⟩
  choose K h using sep
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.biUnion K, fun i j hij ↦ h (i, j) ?_⟩
  exact end_eq_of_subset (Finset.subset_biUnion_of_mem K (Finset.mem_univ (i, j))) hij

/-- In every graph finite families of distinct ends give lower bounds on the cut count. -/
theorem card_end_le_endNumber (D : SimpleGraph V) : ENat.card D.end ≤ D.endNumber := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  rw [← Set.encard_univ] at hn
  obtain ⟨e, _, he⟩ := (Set.le_encard_iff_exists_fin_injective _ n).mp hn
  obtain ⟨K, hK⟩ := exists_cut_injective he
  refine le_iSup_of_le K ?_
  exact (Set.le_encard_iff_exists_fin_injective _ n).mpr
    ⟨fun i ↦ (e i).val (op K), fun i ↦ end_component_infinite (e i) K, hK⟩

variable [D.LocallyFinite]

/-- If the end set is finite, every sufficiently large cut gives a bijection.
Here largeness is by inclusion of a fixed finite set. -/
theorem Connected.exists_cut_bijective [Finite D.end] (c : D.Connected) :
    ∃ K : Finset V, ∀ L : Finset V, K ⊆ L →
      Function.Bijective (fun e : D.end ↦
        (⟨e.val (op L), end_component_infinite e L⟩ :
          {C : D.ComponentCompl L // C.supp.Infinite})) := by
  obtain ⟨K, h⟩ := exists_cut_injective (D := D) (Function.injective_id (α := D.end))
  refine ⟨K, fun L hL ↦ ⟨fun a b he ↦ h ?_, ?_⟩⟩
  · exact end_eq_of_subset hL (congrArg Subtype.val he)
  · intro C
    obtain ⟨e, he⟩ := c.exists_end_of_infinite_component C.property
    exact ⟨e, Subtype.ext he⟩

/-- For connected locally finite graphs, the two counts agree, including zero. -/
theorem Connected.endNumber_eq_card (c : D.Connected) : D.endNumber = ENat.card D.end := by
  refine le_antisymm (iSup_le fun K ↦ ?_) D.card_end_le_endNumber
  let S := {C : D.ComponentCompl K | C.supp.Infinite}
  have lift (C : S) : ∃ e : D.end, e.val (op K) = C.val :=
    c.exists_end_of_infinite_component C.property
  choose e h using lift
  have inj : Function.Injective e := by
    intro C A he
    apply Subtype.ext
    exact (h C).symm.trans ((congrArg (fun d : D.end ↦ d.val (op K)) he).trans (h A))
  exact ENat.card_le_card_of_injective inj

/-- The numerical count is invariant under quasi-isometry. -/
theorem Connected.endNumber_eq_of_quasiIsometry (c : D.Connected) (d : E.Connected)
    [E.LocallyFinite] {f : V → W}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometry f) :
    D.endNumber = E.endNumber := by
  obtain ⟨F, _⟩ := c.exists_ends_equiv d hf
  rw [c.endNumber_eq_card, d.endNumber_eq_card, ENat.card_congr F]

end SimpleGraph
