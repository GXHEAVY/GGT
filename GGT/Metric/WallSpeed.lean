/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.Ring.Periodic

/-!
# Linear growth of wall counts with a periodic error

**Source.** Cornulier, *Commensurated subsets, wallings and cubings*,
[Proposition 6.A.1 and Corollary 6.A.2, p. 42](https://www.normalesup.org/~cornulier/fw.pdf#page=42)
gives an integral slope and bounded nonnegative error for cardinal definite
functions on ℤ. Here the input is a finite set of labels toggled at each
step, transported by a permutation as in
[Dyer's inversion cocycle (4.1.2)](https://arxiv.org/pdf/1108.5557#page=15).
We prove that the error on ℕ is eventually periodic. A finite invariant
part supplies the periodic term. Outside it all overlaps stabilise.
-/

@[expose] public section

open Set Filter
open scoped symmDiff

namespace Equiv.Perm

variable {α : Type*}

/-- Each step toggles the finite set A after permuting the current labels.
In particular the successive values of S are all finite. -/
structure IsWallCocycle (σ : Perm α) (A : Set α) (S : ℕ → Set α) : Prop where
  finite : A.Finite
  zero : S 0 = ∅
  step : ∀ n, S (n + 1) = A ∆ (σ '' S n)

namespace IsWallCocycle

variable {σ : Perm α} {A : Set α} {S : ℕ → Set α} (h : σ.IsWallCocycle A S)

include h

theorem finite_of_index (n : ℕ) : (S n).Finite := by
  induction n with
  | zero => rw [h.zero]; exact finite_empty
  | succ n ih => rw [h.step]; exact h.finite.symmDiff (ih.image _)

theorem add (n m : ℕ) : S (n + m) = S n ∆ ((σ ^ n) '' S m) := by
  induction n with
  | zero => simp [h.zero, Set.symmDiff_def]
  | succ n ih =>
    rw [Nat.succ_add, h.step, ih, image_symmDiff σ.injective, ← symmDiff_assoc,
      ← h.step, pow_succ', coe_mul, image_image, Function.comp_def]

theorem restrict {B : Set α} (hB : σ '' B = B) :
    σ.IsWallCocycle (A ∩ B) (fun n ↦ S n ∩ B) where
  finite := h.finite.inter_of_left B
  zero := by simp [h.zero]
  step n := by rw [h.step, inter_symmDiff_distrib_right, image_inter σ.injective, hB]

/-- Both forward and reverse triangle inequalities follow from the cocycle. -/
theorem ncard_bounds (n m : ℕ) :
    (S (n + m)).ncard ≤ (S n).ncard + (S m).ncard ∧
      (S m).ncard ≤ (S n).ncard + (S (n + m)).ncard := by
  have hf := h.finite_of_index n
  have hg := h.finite_of_index m
  have he := h.add n m
  have card := ncard_image_of_injective (S m) (σ ^ n).injective
  constructor
  · rw [he, ← card]
    exact (ncard_le_ncard symmDiff_subset_union (hf.union (hg.image _))).trans
      (ncard_union_le _ _)
  · have hs : S n ∆ S (n + m) = (σ ^ n) '' S m := by
      rw [he, symmDiff_symmDiff_cancel_left]
    rw [← card, ← hs]
    exact (ncard_le_ncard symmDiff_subset_union (hf.union (h.finite_of_index _))).trans
      (ncard_union_le _ _)

omit h in
private theorem repeat_of_not_injective {β : Type*} {f : ℕ → β} (hf : ¬Function.Injective f) :
    ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hf
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨i, j, hlt, he⟩
  · exact ⟨j, i, hgt, he.symm⟩

omit h in
private theorem finite_part (σ : Perm α) (ha : A.Finite) :
    ∃ B : Set α, B.Finite ∧ σ '' B = B ∧
      ∀ x ∈ A ∩ Bᶜ, Function.Injective fun n : ℕ ↦ (σ ^ n) x := by
  induction A, ha using Set.Finite.induction_on with
  | empty => exact ⟨∅, finite_empty, image_empty _, by simp⟩
  | @insert a A _ _ ih =>
    obtain ⟨B, hB, hσ, hi⟩ := ih
    by_cases h : Function.Injective fun n : ℕ ↦ (σ ^ n) a
    · refine ⟨B, hB, hσ, fun x hx ↦ ?_⟩
      rcases hx with ⟨(rfl | hx), hb⟩
      · exact h
      · exact hi _ ⟨hx, hb⟩
    obtain ⟨i, j, hij, he⟩ := repeat_of_not_injective h
    let C := (fun n : ℕ ↦ (σ ^ n) a) '' {n | n < j}
    have hc : C.Finite := (finite_lt_nat j).image _
    have ha : a ∈ C := ⟨0, Nat.zero_lt_of_lt hij, by simp⟩
    have hC : σ '' C = C := by
      refine eq_of_subset_of_ncard_le ?_ (ncard_image_of_injective C σ.injective).ge hc
      rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      change n < j at hn
      rw [← mul_apply, ← pow_succ']
      rcases (Nat.succ_le_of_lt hn).eq_or_lt with hu | hu
      · subst j; exact ⟨i, hij, he⟩
      · exact ⟨n + 1, hu, rfl⟩
    refine ⟨B ∪ C, hB.union hc, by rw [image_union, hσ, hC], fun x hx ↦ ?_⟩
    rcases hx with ⟨(rfl | hx), hb⟩
    · exact False.elim (hb (Or.inr ha))
    · exact hi _ ⟨hx, fun h ↦ hb (Or.inl h)⟩

/-- A finite invariant set of coordinates gives exact periodicity from time zero. -/
theorem periodic_of_finite {B : Set α} (hB : B.Finite) (hb : ∀ n, S n ⊆ B) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic S p := by
  let := hB.powerset.to_subtype
  let f : ℕ → ↥(𝒫 B) := fun n ↦ ⟨S n, hb n⟩
  obtain ⟨i, j, hij, he⟩ := repeat_of_not_injective
    (f := f) (by
      obtain ⟨x, y, hxy, e⟩ := Finite.exists_ne_map_eq_of_infinite f
      exact fun hi ↦ hxy (hi e))
  have hs : S i = S j := congrArg Subtype.val he
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hx : S p = ∅ := by
    rw [h.add i p] at hs
    apply image_injective.mpr (σ ^ i).injective
    rw [image_empty, ← symmDiff_eq_empty.mpr hs, symmDiff_symmDiff_cancel_left]
  refine ⟨p, by omega, fun n ↦ ?_⟩
  rw [h.add n p, hx, image_empty]
  simp [Set.symmDiff_def]

omit h in
private theorem eventual_disjoint (ha : A.Finite)
    (hi : ∀ x ∈ A, Function.Injective fun n : ℕ ↦ (σ ^ n) x) :
    ∃ N : ℕ, ∀ n ≥ N, Disjoint A ((σ ^ n) '' A) := by
  have hu : ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, ∀ y ∈ A, (σ ^ n) x ≠ y := by
    refine ha.eventually_all.mpr fun x hx ↦ ha.eventually_all.mpr fun y _ ↦ ?_
    by_cases h : ∃ m : ℕ, (σ ^ m) x = y
    · obtain ⟨m, hm⟩ := h
      exact (eventually_gt_atTop m).mono fun n hn hny ↦ hn.ne' (hi x hx (hny.trans hm.symm))
    · exact Eventually.of_forall fun n hn ↦ h ⟨n, hn⟩
  obtain ⟨N, hn⟩ := eventually_atTop.1 hu
  refine ⟨N, fun n hN ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ hy ⟨x, hx, rfl⟩
  exact hn n hN x hx _ hy rfl

/-- The cancellation between the first step and the next n steps stops
changing as soon as the first and all new steps have disjoint labels. -/
private theorem overlap_stabilises
    (hi : ∀ x ∈ A, Function.Injective fun n : ℕ ↦ (σ ^ n) x) :
    ∃ N : ℕ, ∀ n ≥ N, A ∩ (σ '' S n) = A ∩ (σ '' S N) := by
  obtain ⟨N, hN⟩ := eventual_disjoint h.finite hi
  have h1 : S 1 = A := by simpa [h.zero, Set.symmDiff_def] using h.step 0
  refine ⟨N, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hd := disjoint_iff_inter_eq_empty.mp (hN (n + 1) (by omega))
    rw [pow_succ', coe_mul, Function.comp_def] at hd
    rw [h.add n 1, h1, image_symmDiff σ.injective, inter_symmDiff_distrib_left, image_image, hd, ih]
    simp [Set.symmDiff_def]

omit h in
theorem _root_.Set.ncard_symmDiff_add_twice {B : Set α} (hA : A.Finite) (hB : B.Finite) :
    (A ∆ B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have h := ncard_sdiff_add_ncard_of_subset
    (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) (hA.union hB)
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((A ∪ B) \ (A ∩ B)).ncard + _ = _
  have := ncard_union_add_ncard_inter A B hA hB
  omega

/-- If every label has an infinite forward orbit, the counts eventually
grow by a fixed natural number at each step. -/
theorem eventual_add_const
    (hi : ∀ x ∈ A, Function.Injective fun n : ℕ ↦ (σ ^ n) x) :
    ∃ N k : ℕ, ∀ n : ℕ, (S (N + n)).ncard = (S N).ncard + n * k := by
  obtain ⟨N, hN⟩ := h.overlap_stabilises hi
  let c := 2 * (A ∩ (σ '' S N)).ncard
  have hs (n : ℕ) (hn : N ≤ n) : (S (n + 1)).ncard + c = A.ncard + (S n).ncard := by
    have e := ncard_symmDiff_add_twice h.finite ((h.finite_of_index n).image σ)
    rw [← h.step, hN n hn, ncard_image_of_injective _ σ.injective] at e
    exact e
  have he (n : ℕ) :
      (S (N + n)).ncard + n * c = (S N).ncard + n * A.ncard := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.succ_mul, Nat.succ_mul]
      have := hs (N + n) (by omega)
      omega
  have hc : c ≤ A.ncard := by
    by_contra! e
    let n := (S N).ncard + 1
    have hle := Nat.mul_le_mul_left n e
    rw [Nat.mul_succ] at hle
    have hn := he n
    omega
  refine ⟨N, A.ncard - c, fun n ↦ ?_⟩
  have hn := he n
  rw [← Nat.sub_add_cancel hc, Nat.mul_add] at hn
  omega

/-- A wall count has a nonnegative integral slope. Its error is bounded
and nonnegative for all n, and eventually a constant plus a periodic term
vanishing at multiples of the period. -/
theorem ncard_growth :
    ∃ k C : ℕ, (∀ n : ℕ, n * k ≤ (S n).ncard ∧ (S n).ncard ≤ n * k + C) ∧
      ∃ N b p : ℕ, 0 < p ∧ ∃ r : ℕ → ℕ, Function.Periodic r p ∧ r 0 = 0 ∧
        ∀ n ≥ N, (S n).ncard = n * k + b + r n := by
  obtain ⟨B, hf, he, hi⟩ := finite_part σ h.finite
  have hQ := h.restrict he
  have hT := h.restrict (B := Bᶜ) (by rw [image_compl_eq σ.bijective, he])
  let t (n : ℕ) := (S n ∩ Bᶜ).ncard
  let r (n : ℕ) := (S n ∩ B).ncard
  have split (n : ℕ) : (S n).ncard = t n + r n := by
    rw [add_comm]
    exact (ncard_inter_add_ncard_sdiff_eq_ncard _ _ (h.finite_of_index n)).symm
  obtain ⟨p, hp, hper⟩ := hQ.periodic_of_finite hf (fun _ ↦ inter_subset_right)
  obtain ⟨N, k, hstep⟩ := hT.eventual_add_const hi
  change ∀ n : ℕ, t (N + n) = t N + n * k at hstep
  have bounds (n : ℕ) : n * k ≤ t n ∧ t n ≤ n * k + 2 * t N := by
    have ht : t (N + n) ≤ t N + t n ∧ t n ≤ t N + t (N + n) := hT.ncard_bounds N n
    rw [hstep] at ht
    omega
  refine ⟨k, 2 * t N + B.ncard, fun n ↦ ?_, N, t N - N * k, p, hp, r, ?_, ?_, ?_⟩
  · rw [split]
    have hr : r n ≤ B.ncard := ncard_le_ncard inter_subset_right hf
    have := bounds n
    omega
  · exact fun n ↦ congrArg Set.ncard (hper n)
  · simp [r, h.zero]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [split, hstep, Nat.add_mul]
    have := (bounds N).1
    omega

end IsWallCocycle

end Equiv.Perm
