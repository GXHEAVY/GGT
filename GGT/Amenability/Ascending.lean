/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.InvariantProbability
public import GGT.Amenability.ShiftMean

/-!
# Adjoining an element that conjugates an amenable subgroup into itself

**Source.** Löh, *Ergodic Theory of Groups*,
[Prop. 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
The result follows from directed unions and extensions by cyclic groups.
We construct an invariant probability directly by averaging forward translates.
-/

public section

open Set
open scoped Pointwise ENNReal

namespace MulAction.HasInvariantProbability

variable {G H : Type*} [Group G] [Group H]

/-- It suffices to check invariance on generators. -/
theorem of_generators {S : Set H} (hs : Subgroup.closure S = ⊤)
    {X : Type*} [MulAction H X] (m : Set X → ℝ≥0∞) (h1 : m univ = 1)
    (hadd : ∀ s u, Disjoint s u → m (s ∪ u) = m s + m u)
    (hinv : ∀ g ∈ S, ∀ s : Set X, m (g • s) = m s) :
    HasInvariantProbability H X := by
  refine ⟨m, h1, hadd, fun g ↦ ?_⟩
  have hg : g ∈ Subgroup.closure S := hs.symm ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (p := fun a _ ↦ ∀ s : Set X, m (a • s) = m s) hinv
    (by simp) ?_ ?_ hg
  · intro a b _ _ ha hb s
    rw [mul_smul, ha, hb]
  · intro a _ ha s
    simpa using (ha (a⁻¹ • s)).symm

/-- The base homomorphism need not be injective. Only the forward conjugation
inclusion is required, so strictly ascending extensions are covered. -/
theorem of_ascending (h : HasInvariantProbability G G) (f : G →* H) (t : H)
    (ht : ∀ g, ∃ b, t * f g = f b * t)
    (hs : Subgroup.closure (insert t (range f)) = ⊤) :
    HasInvariantProbability H H := by
  obtain ⟨m, h1, hadd, hinv⟩ := h
  let p := fun s : Set H ↦ m (f ⁻¹' s)
  have hp (s : Set H) : p s ≤ 1 := by
    have he := hadd (f ⁻¹' s) (f ⁻¹' s)ᶜ disjoint_compl_right
    rw [union_compl_self, h1] at he
    exact le_self_add.trans_eq he.symm
  have hi (g : G) (s : Set H) : p (f g • s) = p s := by
    have he : f ⁻¹' (f g • s) = g • (f ⁻¹' s) := by
      ext x
      simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, map_mul, map_inv]
    exact (congrArg m he).trans (hinv g _)
  have move (g : G) (n : ℕ) : ∃ b, t ^ n * f g = f b * t ^ n := by
    induction n with
    | zero => exact ⟨g, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := ht a
      exact ⟨b, by rw [pow_succ', mul_assoc, ha, ← mul_assoc, hb, mul_assoc]⟩
  apply of_generators hs (fun s ↦ ENNReal.shiftMean fun n ↦ p (t ^ n • s))
  · simp only [smul_set_univ, p, preimage_univ, h1, ENNReal.shiftMean_one]
  · intro s u hd
    have he (n : ℕ) : p (t ^ n • (s ∪ u)) = p (t ^ n • s) + p (t ^ n • u) := by
      rw [smul_set_union]
      exact hadd _ _ ((disjoint_smul_set.mpr hd).preimage f)
    simp only [he, ENNReal.shiftMean_add]
  · intro v hv s
    rcases hv with hvt | ⟨g, rfl⟩
    · subst v
      simp only [← mul_smul, ← pow_succ]
      exact ENNReal.shiftMean_succ (f := fun n ↦ p (t ^ n • s)) (fun _ ↦ hp _)
    · apply congrArg ENNReal.shiftMean
      funext n
      obtain ⟨b, hb⟩ := move g n
      rw [← mul_smul, hb, mul_smul, hi]

end MulAction.HasInvariantProbability
