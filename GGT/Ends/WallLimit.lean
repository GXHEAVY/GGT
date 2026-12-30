/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallClass
public import GGT.Ends.WallEnd

/-!
# Every Gromov class has a wall representative

**Source.** Compare Oyakawa, [Lemma 5.4](https://arxiv.org/pdf/2509.04613v2#page=22),
for surjectivity in the uniformly locally finite hyperbolic setting.
We take an ultrafilter limit of a sequence and keep only countably
many finite requests. No degree or hyperbolicity bound is needed.
-/

@[expose] public section

open Filter Set
open scoped symmDiff

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}

theorem exists_limit (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (r : D.GromovSeq o) (U : Ultrafilter ℕ) (hu : U.toFilter ≤ atTop) :
    ∃ b : Boundary W, ∀ F, ∀ᶠ n in U.toFilter, r.val n ∈ b.sector F := by
  classical
  apply limit_of_separation
  intro y
  obtain ⟨N, hN⟩ := r.property (D.dist o y)
  have hf := (h.count (g.connected (r.val N) o)).1
  refine ⟨hf.toFinset, ((eventually_ge_atTop N).filter_mono hu).mono fun n hn he ↦ ?_⟩
  have hs : ((W (r.val N) ∆ W o) ∩ (W (r.val n) ∆ W o)) ⊆ W o ∆ W y := by
    rintro i ⟨hi, hj⟩
    have ha : i ∈ W (r.val n) ↔ i ∈ W y := he i (hf.mem_toFinset.mpr hi)
    rw [mem_symmDiff] at hj ⊢
    tauto
  obtain ⟨hy, hd⟩ := h.count (g.connected o y)
  have hc := ncard_le_ncard hs hy
  rw [hd] at hc
  have h₁ := h.common_count g o (r.val N) (r.val n)
  have h₂ := hN N le_rfl n hn
  omega

theorem toGromov_eq_of_limit (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {b : Boundary W} {r : D.GromovSeq o} {U : Ultrafilter ℕ} (hu : U.toFilter ≤ atTop)
    (hb : ∀ F, ∀ᶠ n in U.toFilter, r.val n ∈ b.sector F) :
    b.toGromov h g o = GromovBoundary.mk r := by
  obtain ⟨s, hs, _⟩ := b.exists_samples h g o ∅
  choose F hk hf _ using hs
  classical
  choose f he ht using fun n ↦
    (((eventually_ge_atTop n).filter_mono hu).and
      (hb ((Finset.range (n + 1)).biUnion F))).exists
  have ha : b.Samples o (r.val ∘ f) := by
    intro k
    refine ⟨F k, hk k, hf k, (eventually_ge_atTop k).mono fun n hn i hi ↦ ht n i ?_⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hi⟩
  refine (toGromov_eq (r := ⟨_, ha.gromov h g⟩) h g ha).trans ?_
  apply GromovBoundary.sound
  intro k
  obtain ⟨N, hN⟩ := r.property k
  exact ⟨N, fun i hi j hj ↦ hN _ (hi.trans (he i)) _ hj⟩

theorem toGromov_surjective (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    Function.Surjective (fun b : Boundary W ↦ b.toGromov h g o) := by
  intro x
  induction x using Quot.inductionOn with
  | h r =>
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have hu : U.toFilter ≤ atTop := Ultrafilter.of_le _
    obtain ⟨b, hb⟩ := exists_limit h g r U hu
    exact ⟨b, toGromov_eq_of_limit h g hu hb⟩

end SimpleGraph.WallDual.Boundary
