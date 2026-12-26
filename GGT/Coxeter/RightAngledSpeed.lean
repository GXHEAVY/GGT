/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.RightAngledWindows
public import GGT.Coxeter.WindowBound
import Mathlib.Tactic.Linarith

/-!
# Stable length of a right-angled cyclic geodesic

**Sources.** [Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
describes graph product normal forms. Compare the power formula for irreducible
cyclically reduced elements of syllable length greater than one in
[Berlai and Ferov, Lemma 11.1](https://arxiv.org/pdf/1806.09926#page=34).
We count nonfloating letters of a cyclic geodesic and identify this count
with both stable length and the number of shortest one-letter extensions.
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) {w : List (ι × Bool)}

theorem cyclic_rotate (h : P.HasLocalPowers w.length w) (i : ℕ) :
    P.HasLocalPowers (w.rotate i).length (w.rotate i) := by
  rw [hasLocalPowers_length_iff]
  intro j hj
  rw [List.length_rotate] at hj
  rw [List.rotate_rotate, ← List.rotate_mod]
  exact (P.hasLocalPowers_length_iff w).mp h _ (Nat.mod_lt _ (by omega))

theorem stableWordLength_rotate {i : ℕ} (hi : i ≤ w.length) :
    P.stableWordLength (P.wordProd (w.rotate i)) = P.stableWordLength (P.wordProd w) := by
  rw [P.wordProd_rotate w hi]
  simpa using P.stableWordLength_conj (P.wordProd w) (P.wordProd (w.take i))⁻¹

end Group.Generators

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {w : List (B × Bool)} {a : B × Bool}

local notation "P" => cs.generators

open Classical in
private noncomputable def activeCount (w : List (B × Bool)) : ℕ :=
  w.countP (fun b ↦ decide (¬cs.Floating w b))

private theorem activeCount_rotate (i : ℕ) :
    cs.activeCount (w.rotate i) = cs.activeCount w := by
  classical
  unfold activeCount
  apply (w.rotate_perm i).countP_congr
  intro b _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [Floating, List.mem_rotate]

private theorem activeCount_cons (ha : cs.Floating (a :: w) a) :
    cs.activeCount (a :: w) = cs.activeCount w := by
  classical
  unfold activeCount
  rw [List.countP_cons, ite_eq_right (by simpa using ha), add_zero]
  apply List.countP_congr
  intro b hb
  rw [decide_eq_true_iff, decide_eq_true_iff]
  simp only [Floating, List.forall_mem_cons,
    (ha b (List.mem_cons_of_mem a hb)).symm, true_and]

private theorem commute_prod (ha : cs.Floating w a) :
    Commute (cs.simple a.1) ((P).wordProd w) := by
  rw [cs.generators_wordProd]
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, wordProd_cons]
    exact (ha b List.mem_cons_self).mul_right (ih fun c hc ↦ ha c (List.mem_cons_of_mem _ hc))

private theorem floating_speed (ha : cs.Floating (a :: w) a) :
    (P).stableWordLength ((P).wordProd (a :: w)) = (P).stableWordLength ((P).wordProd w) := by
  have he : ((P).wordProd (a :: w)) ^ 2 = ((P).wordProd w) ^ 2 := by
    rw [cs.generators_wordProd, List.map_cons, wordProd_cons, ← cs.generators_wordProd]
    have hc : cs.Floating w a := fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
    rw [(cs.commute_prod hc).mul_pow, simple_sq, one_mul]
  have h := congrArg (P).stableWordLength he
  rw [Group.Generators.stableWordLength_pow, Group.Generators.stableWordLength_pow] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ (0 : ℝ)) h

private theorem cyclic_tail_of_floating (ha : cs.Floating (a :: w) a)
    (h : (P).HasLocalPowers (a :: w).length (a :: w)) : (P).HasLocalPowers w.length w := by
  rw [Group.Generators.hasLocalPowers_length_iff]
  intro i hi
  have hg := ((P).hasLocalPowers_length_iff _).mp h (i + 1) (by simpa)
  have hc : cs.Floating (w.drop i) a := fun b hb ↦
    ha b (List.mem_cons_of_mem _ (List.mem_of_mem_drop hb))
  have he : (P).wordProd ((a :: w).rotate (i + 1)) =
      cs.simple a.1 * (P).wordProd (w.rotate i) := by
    rw [List.rotate_cons_succ, List.rotate_eq_drop_append_take
      (by simp; omega : i ≤ (w ++ [a]).length), List.drop_append_of_le_length hi.le,
      List.take_append_of_le_length hi.le, List.rotate_eq_drop_append_take hi.le,
      Group.Generators.wordProd_append, Group.Generators.wordProd_append,
      Group.Generators.wordProd_append, cs.generators_wordProd [a]]
    simp only [List.map_singleton, wordProd_cons, wordProd_nil, mul_one]
    rw [← (cs.commute_prod hc).eq, mul_assoc]
  have hb := (P).wordLength_mul_le (cs.simple a.1) ((P).wordProd (w.rotate i))
  rw [← he, hg.eq, List.length_rotate, List.length_cons,
    cs.generators_wordLength (cs.simple _), cs.length_simple] at hb
  apply Nat.le_antisymm ((P).wordLength_wordProd_le _)
  rw [List.length_rotate]
  omega

private theorem countP_sum {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = ∑ i ∈ Finset.range l.length,
      if l[i]?.map p = some true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ih]
    simp

variable (hr : M.IsRightAngled)

include hr

private theorem card_eq_activeCount (h : (P).HasLocalPowers w.length w) :
    ((P).geodesicOffsets (w.length + 1) w).card = cs.activeCount w := by
  classical
  rw [activeCount, countP_sum, Group.Generators.geodesicOffsets, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := Finset.mem_range.mp hi
  have he := cs.mem_geodesicOffsets_iff_not_floating hr h ht
  rw [Group.Generators.mem_geodesicOffsets, and_iff_right ht] at he
  simp [List.getElem?_eq_getElem ht, he]

private theorem speed_eq_activeCount {w : List (B × Bool)} (h : (P).HasLocalPowers w.length w) :
    (P).stableWordLength ((P).wordProd w) = cs.activeCount w := by
  classical
  by_cases hf : ∃ a ∈ w, cs.Floating w a
  · obtain ⟨a, ha, hf⟩ := hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hg := (P).cyclic_rotate h i
    have hh := List.head?_rotate hi
    rw [List.getElem?_eq_getElem hi] at hh
    rw [← (P).stableWordLength_rotate hi.le, ← cs.activeCount_rotate (w := w) i]
    have hf' : cs.Floating (w.rotate i) w[i] := fun b hb ↦ hf b (List.mem_rotate.mp hb)
    cases he : w.rotate i with
    | nil => simp [he] at hh
    | cons a u =>
      rw [he] at hg hh hf'
      have ha : a = w[i] := Option.some.inj hh
      rw [← ha] at hf'
      rw [cs.floating_speed hf', cs.activeCount_cons hf']
      exact speed_eq_activeCount (cs.cyclic_tail_of_floating hf' hg)
  · have hfull : (P).HasLocalPowers (w.length + 1) w := by
      rw [← Group.Generators.geodesicOffsets_eq_range_iff]
      ext i
      constructor
      · intro hi
        exact Finset.mem_range.mpr (((P).mem_geodesicOffsets.mp hi).1)
      · intro hi
        have hi' := Finset.mem_range.mp hi
        exact (cs.mem_geodesicOffsets_iff_not_floating hr h hi').mpr
          fun he ↦ hf ⟨_, List.getElem_mem hi', he⟩
    rw [← cs.card_eq_activeCount hr h,
      ((P).geodesicOffsets_eq_range_iff _ _).mpr hfull, Finset.card_range]
    exact ((P).stableWordLength_eq_length_iff_all_windows _).mpr
      ((cs.rightAngled_local_iff_all hr).mp hfull)
termination_by w.length
decreasing_by
  have he' := congrArg List.length he
  simp only [List.length_rotate, List.length_cons] at he'
  omega

/-- In right-angled systems the wall bound is exact. -/
theorem rightAngled_stableWordLength_eq_card (h : (P).HasLocalPowers w.length w) :
    (P).stableWordLength ((P).wordProd w) =
      ((P).geodesicOffsets (w.length + 1) w).card := by
  rw [cs.card_eq_activeCount hr h, cs.speed_eq_activeCount hr h]

end CoxeterSystem
