/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Paradoxical
public import GGT.Amenability.Counting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Følner criterion and Tarski alternative for group actions

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorems 7 and 25](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
Use finite sets directed by the moves tested and the requested precision,
without any countability assumption on the group or the set.
-/

public section

open MeasureTheory Filter Set
open scoped Pointwise ENNReal Topology symmDiff

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The external boundary for a family of moves controls each symmetric difference. -/
theorem ncard_smul_symmDiff_le {K : Set G} (hk : K.Finite) {s : Set X} (hs : s.Finite)
    {g : G} (hg : g ∈ K) : ((g • s) ∆ s).ncard ≤ 2 * (K • s \ s).ncard := by
  have heq : (g • s).ncard = s.ncard := ncard_image_of_injective s (MulAction.injective g)
  have hd := (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hs.smul_set hs).mp heq
  have hle := ncard_le_ncard (sdiff_subset_sdiff (smul_set_subset_smul hg) Subset.rfl)
    (show (K • s \ s).Finite from (hk.smul hs).sdiff)
  rw [symmDiff_def, two_mul]
  exact (ncard_union_le _ _).trans (Nat.add_le_add hle (hd.symm.trans_le hle))

/-- A net of finite Følner sets for counting measure. -/
theorem FoelnerCondition.exists_isFoelner [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (h : FoelnerCondition G X) :
    ∃ F : Finset G × ℕ → Set X, (∀ i, (F i).Finite ∧ (F i).Nonempty) ∧
      IsFoelner G Measure.count atTop F := by
  classical
  choose F hf hb using fun i : Finset G × ℕ ↦ h i.1 i.1.finite_toSet i.2
  have hpos (i) : 0 < (F i).ncard := lt_of_le_of_lt (Nat.zero_le _) (hb i)
  have := Measure.count_invariant (G := G) (X := X)
  refine ⟨F, fun i ↦ ⟨hf i, (ncard_pos (hf i)).mp (hpos i)⟩,
    Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete, ?_, ?_, fun g ↦ ?_⟩
  · refine Eventually.of_forall fun i ↦ ?_
    rw [Measure.count_eq_cast (hf i)]
    exact Nat.cast_ne_zero.mpr (hpos i).ne'
  · exact Eventually.of_forall fun i ↦ (Measure.count_apply_lt_top.mpr (hf i)).ne
  have ht : Tendsto (fun i : Finset G × ℕ ↦ i.2 + 1) atTop atTop := by
    refine tendsto_atTop.mpr fun n ↦ ?_
    filter_upwards [eventually_ge_atTop ((∅ : Finset G), n)] with i hi
    exact hi.2.trans (Nat.le_succ _)
  have hz := ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp ht)
  rw [ENNReal.ofReal_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (({g} : Finset G), 0)] with i hi
  have hg : g ∈ (i.1 : Set G) := hi.1 (Finset.mem_singleton_self g)
  have hsd := ncard_smul_symmDiff_le i.1.finite_toSet (hf i) hg
  have hn : ((g • F i) ∆ F i).ncard * (i.2 + 1) ≤ 2 * (F i).ncard := by
    apply (Nat.mul_le_mul_right _ hsd).trans
    rw [mul_assoc, mul_comm _ (i.2 + 1)]
    exact Nat.mul_le_mul_left _ (hb i).le
  have hp : (0 : ℝ) < (F i).ncard := Nat.cast_pos.mpr (hpos i)
  have hdiv : (((g • F i) ∆ F i).ncard : ℝ) / (F i).ncard ≤ 2 / ((i.2 + 1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hp (Nat.cast_pos.mpr (Nat.succ_pos i.2))).mpr
    exact_mod_cast hn
  have hb' := ENNReal.ofReal_le_ofReal hdiv
  rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hb'
  rw [Measure.count_eq_cast (((hf i).smul_set (a := g)).symmDiff (hf i)),
    Measure.count_eq_cast (hf i)]
  exact hb'

theorem FoelnerCondition.amenable (h : FoelnerCondition G X) : HasInvariantProbability G X := by
  classical
  let : MeasurableSpace X := ⊤
  let := Measure.count_invariant (G := G) (X := X)
  obtain ⟨_, _, hf⟩ := h.exists_isFoelner
  obtain ⟨m, h1, hadd, hinv⟩ := hf.amenable
  exact ⟨m, h1, fun s t ↦ hadd s t MeasurableSet.of_discrete, hinv⟩

theorem amenable_iff_foelnerCondition :
    HasInvariantProbability G X ↔ FoelnerCondition G X :=
  ⟨HasInvariantProbability.foelnerCondition, FoelnerCondition.amenable⟩

/-- The Tarski alternative, with a bijection moving points by finitely many
group elements as the witness to paradoxicality. -/
theorem isParadoxical_iff_not_amenable :
    IsParadoxical G X ↔ ¬ HasInvariantProbability G X :=
  ⟨fun h ha ↦ ha.not_isParadoxical h, fun h ↦
    isParadoxical_of_not_foelnerCondition (mt FoelnerCondition.amenable h)⟩

end MulAction
