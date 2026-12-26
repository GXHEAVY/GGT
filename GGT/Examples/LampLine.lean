/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampWindows
public import GGT.Growth.LampConjugacy
public import GGT.Growth.LampDrift
public import GGT.Growth.LampTurn

/-!
# Cyclic geodesics with integer lamps on the integer line

**Sources.** Ciobanu, Hermiller, Holt and Rees,
[§1, p. 2](https://www.math.unl.edu/~shermiller2/webppr/conjugacylanguages.pdf#page=2)
distinguish cyclic geodesics from conjugacy geodesics.
Mercier, [Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
computes conjugacy length from cosets of the cursor subgroup. For the split
generators here, a moving cyclic geodesic has shortest powers. Combining this
with stationary words gives a window count for every cyclic geodesic.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative Cursor

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep Int.unitStep
local notation "Word" => List ((Unit ⊕ Unit) × Bool)

variable {w : Word}

private theorem monotone_count {b : Bool} (h : step (!b) ∉ w) :
    (if b then 0 ≤ displacement w else displacement w ≤ 0) ∧
      lampCount w + (displacement w).natAbs = w.length := by
  induction w with
  | nil => simp [lampCount]
  | cons a w ih =>
    have ht := ih (fun he ↦ h (List.mem_cons_of_mem _ he))
    obtain ⟨i | i, t⟩ := a <;> cases i
    · simp only [displacement_lamp, lampCount, List.length_cons]
      exact ⟨ht.1, by omega⟩
    · have he : t = b := by
        cases b <;> cases t <;> first | rfl | exact (h List.mem_cons_self).elim
      subst t
      change (if b then 0 ≤ displacement (step b :: w) else displacement (step b :: w) ≤ 0) ∧
        lampCount w + (displacement (step b :: w)).natAbs = w.length + 1
      cases b <;> simp at ht ⊢ <;> omega

/-- Cutting immediately before a move puts all lamps in an interval of width
exactly the absolute displacement. -/
private theorem monotone_interval {b : Bool} (h : step (!b) ∉ w) :
    let d := displacement (step b :: w)
    let a := if b then 1 else d
    InLampInterval ((P).wordProd (step b :: w)) a (a + |d|) := by
  intro d a i hi
  let m := ((P).wordProd [step b]).val.right
  have hm : m.toAdd = if b then 1 else -1 := by
    change displacement [step b] = _
    simp
  have hl : ((P).wordProd [step b]).val.left i = 1 := by
    cases b <;> simp [step, generators]
  rw [← List.singleton_append, (P).wordProd_append] at hi
  have hh : ((P).wordProd w).val.left (m⁻¹ * i) ≠ 1 := by
    simpa [m, hl] using hi
  obtain ⟨u, v, e, hu⟩ := exists_split_of_lit Int.unitStep Int.unitStep w hh
  have hd : d = m.toAdd + displacement u + displacement v := by
    simp [d, e, hm, add_assoc]
  have he : displacement u = -m.toAdd + i.toAdd := by
    rw [displacement, hu, toAdd_mul, toAdd_inv]
  rw [e, List.mem_append, not_or] at h
  have h₁ := (monotone_count h.1).1
  have h₂ := (monotone_count h.2).1
  cases b <;> simp only [a, Bool.false_eq_true, ↓reduceIte] at hm h₁ h₂ ⊢ <;>
    cases le_total 0 d with
    | inl hp => rw [abs_of_nonneg hp]; omega
    | inr hp => rw [abs_of_nonpos hp]; omega

private theorem speed_of_forward {b : Bool} (hw : (P).HasLocalPowers w.length w)
    (hd : forward b (displacement w)) :
    (P).stableWordLength ((P).wordProd w) = w.length := by
  have ht := opposite_step_not_mem hw hd
  obtain ⟨p, s, rfl⟩ := List.mem_iff_append.mp (step_mem_of_forward hd)
  let u := s ++ p
  have he : (p ++ step b :: s).rotate p.length = step b :: u := by
    rw [List.rotate_append_length_eq, List.cons_append]
  have hi : p.length < (p ++ step b :: s).length := by simp
  have hg : (P).IsGeodesic (step b :: u) := by
    rw [← he]
    exact ((P).hasLocalPowers_length_iff _).mp hw _ hi
  have hn : step (!b) ∉ step b :: u := by rwa [← he, List.mem_rotate]
  have hu : step (!b) ∉ u := fun h ↦ hn (List.mem_cons_of_mem _ h)
  have h := (monotone_interval hu).stableWordLength_eq_of_width
    (show ((P).wordProd (step b :: u)).val.right.toAdd = displacement (step b :: u) from rfl)
  rw [lampMass_wordProd Int.unitStep hg, (monotone_count hn).2, ← he, List.length_rotate,
    (P).wordProd_rotate _ hi.le] at h
  have hc := (P).stableWordLength_conj ((P).wordProd (p ++ step b :: s)) ((P).wordProd p)⁻¹
  rw [inv_inv] at hc
  simpa [hc] using h

/-- Every moving cyclic geodesic in ℤ ≀ ℤ has full stable speed. -/
theorem moving_line_stableWordLength (hw : (P).HasLocalPowers w.length w)
    (hd : ((P).wordProd w).val.right ≠ 1) :
    (P).stableWordLength ((P).wordProd w) = w.length := by
  have hn : displacement w ≠ 0 := fun he ↦ hd (toAdd.injective he)
  rcases lt_or_gt_of_ne hn with h | h
  · exact speed_of_forward (b := false) hw h
  · exact speed_of_forward (b := true) hw h

/-- For a moving period, a test at one period already decides all repetitions. -/
theorem moving_line_cyclic_iff_all (hd : ((P).wordProd w).val.right ≠ 1) :
    (P).HasLocalPowers w.length w ↔ ∀ k, (P).HasLocalPowers k w := by
  exact ⟨fun hw ↦ ((P).stableWordLength_eq_length_iff_all_windows w).mp
    (moving_line_stableWordLength hw hd), fun hall ↦ hall _⟩

/-- For the split generators of ℤ ≀ ℤ, cyclic geodesics coincide with conjugacy geodesics. -/
theorem line_cyclic_iff_conjugacy (w : Word) :
    (P).HasLocalPowers w.length w ↔ (P).IsConjugacyGeodesic w := by
  by_cases hd : ((P).wordProd w).val.right = 1
  · exact stationary_cyclic_iff_conjugacy Int.unitStep Int.unitStep hd
  refine ⟨fun hw z ↦ ?_, fun h ↦ h.hasLocalPowers⟩
  have h := (P).stableWordLength_le_length (z * (P).wordProd w * z⁻¹)
  rw [(P).stableWordLength_conj, moving_line_stableWordLength hw hd] at h
  exact_mod_cast h

/-- The count of shortest windows one letter longer than a period works for
every cyclic geodesic, whether or not the cursor returns to its starting point. -/
theorem line_stableWordLength_eq_card (hw : (P).HasLocalPowers w.length w) :
    (P).stableWordLength ((P).wordProd w) = ((P).geodesicOffsets (w.length + 1) w).card := by
  by_cases hd : ((P).wordProd w).val.right = 1
  · exact stableWordLength_eq_card_geodesicOffsets Int.unitStep hw hd
  rw [moving_line_stableWordLength hw hd,
    ((P).geodesicOffsets_eq_range_iff _ _).mpr ((moving_line_cyclic_iff_all hd).mp hw _),
    Finset.card_range]

/-- A window of one period plus one letter suffices for every signed period in ℤ ≀ ℤ. -/
theorem line_local_iff_all (w : Word) :
    (P).HasLocalPowers (w.length + 1) w ↔ ∀ k, (P).HasLocalPowers k w := by
  by_cases hd : ((P).wordProd w).val.right = 1
  · exact stationary_local_iff_all Int.unitStep hd
  refine ⟨fun hw ↦ (moving_line_cyclic_iff_all hd).mp ?_, fun h ↦ h _⟩
  exact fun m i j hij hj hk ↦ hw m i j hij hj (hk.trans (Nat.le_succ _))

end RestrictedWreath
