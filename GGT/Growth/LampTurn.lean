/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampSpeed
public import GGT.Presentation.Rotations

/-!
# A cyclic geodesic with nonzero displacement cannot double back

**Source.** Brieussel and Gournay, [Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate adjustment and travel in a shortest word. Here a repeated visit lets
us remove a pair of moves from a cyclic shift when the cursor moves both ways.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep Int.unitStep
local notation "Letter" => ((Unit ⊕ Unit) × Bool)
local notation "Word" => List Letter

namespace Cursor

/-- Net cursor displacement of a word. -/
noncomputable def displacement (w : Word) : ℤ := ((P).wordProd w).val.right.toAdd

/-- Move in the indicated direction. -/
def step (b : Bool) : Letter := (.inr (), b)

private def unit (b : Bool) : D := ofAdd (if b then 1 else -1)

/-- The chosen direction agrees with a nonzero displacement. -/
def forward (b : Bool) (d : ℤ) : Prop := if b then 0 < d else d < 0

@[simp] theorem displacement_nil : displacement [] = 0 := by simp [displacement]

@[simp] theorem displacement_append (u v : Word) :
    displacement (u ++ v) = displacement u + displacement v := by
  simp [displacement, Group.Generators.wordProd_append]

@[simp] theorem displacement_lamp (b : Bool) (u : Word) :
    displacement ((.inl (), b) :: u) = displacement u := by
  cases b <;> simp [displacement, Group.Generators.wordProd_cons, generators]

private theorem wordProd_step (b : Bool) :
    (P).wordProd [step b] = move D D (unit b) := by
  cases b <;> simp [step, generators, Int.unitStep, unit, ofAdd_neg]

@[simp] theorem displacement_step (b : Bool) (u : Word) :
    displacement (step b :: u) = (if b then 1 else -1) + displacement u := by
  rw [← List.singleton_append, displacement_append]
  simp [displacement, wordProd_step, unit]

private theorem displacement_bound (a : Letter) :
    -1 ≤ displacement [a] ∧ displacement [a] ≤ 1 := by
  obtain ⟨⟨⟩ | ⟨⟩, b⟩ := a
  · change -1 ≤ displacement [(.inl (), b)] ∧ displacement [(.inl (), b)] ≤ 1
    simp
  · change -1 ≤ displacement [step b] ∧ displacement [step b] ≤ 1
    cases b <;> simp

/-- The cursor visits each integer between its endpoints, including both endpoints. -/
theorem exists_prefix (w : Word) (k : ℤ)
    (hk : 0 ≤ k ∧ k ≤ displacement w ∨ displacement w ≤ k ∧ k ≤ 0) :
    ∃ u v, w = u ++ v ∧ displacement u = k := by
  induction w generalizing k with
  | nil => simp at hk; exact ⟨[], [], rfl, by simp; omega⟩
  | cons a w ih =>
    by_cases h : k = 0
    · exact ⟨[], a :: w, rfl, h.symm⟩
    have ha := displacement_bound a
    rw [← List.singleton_append, displacement_append] at hk
    obtain ⟨u, v, rfl, hu⟩ := ih (k - displacement [a]) (by omega)
    exact ⟨a :: u, v, rfl, by rw [← List.singleton_append, displacement_append]; omega⟩

private theorem lamp_after_prefix (x : RestrictedWreath D D) (a : D) :
    lamp D D x.val.right a * x = x * lamp D D 1 a := by
  apply Subtype.ext
  ext i <;> simp [mul_inv_eq_one, mul_comm]

/-- A step, adjustments, and a step back waste two letters when the cursor will
pass through the same site later. Place those adjustments at the later visit. -/
private theorem not_geodesic_turn (b : Bool) (u v : Word) {a : D}
    (hu : (P).wordProd u = lamp D D 1 a) (hd : forward b (displacement v)) :
    ¬ (P).IsGeodesic ([step b] ++ u ++ [step (!b)] ++ v) := by
  intro h
  have hk : 0 ≤ (unit b).toAdd ∧ (unit b).toAdd ≤ displacement v ∨
      displacement v ≤ (unit b).toAdd ∧ (unit b).toAdd ≤ 0 := by
    cases b <;> simp [unit, forward] at hd ⊢ <;> omega
  obtain ⟨p, s, rfl, hp⟩ := exists_prefix v _ hk
  have hm : ((P).wordProd p).val.right = unit b := toAdd.injective hp
  have he : (P).wordProd ([step b] ++ u ++ [step (!b)] ++ (p ++ s)) =
      (P).wordProd (p ++ u ++ s) := by
    have hi : unit (!b) = (unit b)⁻¹ := by cases b <;> simp [unit, ofAdd_neg]
    simp only [Group.Generators.wordProd_append, wordProd_step, hu, hi, map_inv,
      move_lamp, mul_one]
    rw [← hm, ← mul_assoc, lamp_after_prefix]
  have hl := h.eq
  rw [he] at hl
  have hs := (P).wordLength_wordProd_le (p ++ u ++ s)
  simp only [List.length_append, List.length_singleton] at hl hs
  omega

private theorem exists_turn (b : Bool) (w : Word) (hn : step (!b) ∈ w)
    (u : Word) {a : D} (hu : (P).wordProd u = lamp D D 1 a) :
    ∃ p s v z, [step b] ++ u ++ w = p ++ ([step b] ++ s ++ [step (!b)] ++ v) ∧
      (P).wordProd s = lamp D D 1 z := by
  induction w generalizing u a with
  | nil => simp at hn
  | cons c w ih =>
    obtain ⟨i | i, t⟩ := c
    · cases i
      have ht : (P).wordProd [(.inl (), t)] = lamp D D 1 (unit t) := by
        cases t <;> simp [generators, Int.unitStep, unit, ofAdd_neg]
      have hw : step (!b) ∈ w := by simpa [step] using hn
      have he : (P).wordProd (u ++ [(.inl (), t)]) = lamp D D 1 (a * unit t) := by
        rw [(P).wordProd_append, hu, ht, map_mul]
      simpa using ih hw _ he
    · cases i
      by_cases ht : t = !b
      · subst t
        exact ⟨[], u, w, a, by simp [step], hu⟩
      · have he : t = b := by
          cases t <;> cases b <;> first | rfl | exact (ht rfl).elim
        subst t
        have hw : step (!b) ∈ w := by simpa [step] using hn
        obtain ⟨p, s, v, z, he, hz⟩ := ih hw [] (a := 1) (by simp)
        refine ⟨[step b] ++ u ++ p, s, v, z, ?_, hz⟩
        rw [List.append_assoc ([step b] ++ u) p, ← he]
        rfl

theorem step_mem_of_forward {b : Bool} {w : Word} (h : forward b (displacement w)) :
    step b ∈ w := by
  induction w with
  | nil => cases b <;> simp [forward] at h
  | cons a w ih =>
    obtain ⟨i | i, t⟩ := a <;> cases i
    · exact List.mem_cons_of_mem _ (ih (by simpa using h))
    · change forward b (displacement (step t :: w)) at h
      by_cases ht : t = b
      · subst t
        exact List.mem_cons_self
      apply List.mem_cons_of_mem _ ∘ ih
      cases b <;> cases t <;> simp [forward] at ht h ⊢ <;> omega

/-- For a cyclic geodesic with nonzero displacement, all moves point the same way. -/
theorem opposite_step_not_mem {b : Bool} {w : Word} (hw : (P).HasLocalPowers w.length w)
    (hd : forward b (displacement w)) : step (!b) ∉ w := by
  intro hn
  have ht := step_mem_of_forward hd
  have hpos := List.length_pos_of_mem ht
  have hall (i : ℕ) : (P).IsGeodesic (w.rotate i) := by
    rw [← List.rotate_mod]
    exact ((P).hasLocalPowers_length_iff w).mp hw _ (Nat.mod_lt _ hpos)
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ht
  have hr : step (!b) ∈ r ++ l := by
    have h := (List.mem_rotate (n := l.length)).mpr hn
    rw [List.rotate_append_length_eq, List.cons_append] at h
    simpa [step] using h
  obtain ⟨p, u, v, z, he, hu⟩ := exists_turn b _ hr [] (a := 1) (by simp)
  change step b :: (r ++ l) = p ++ ([step b] ++ u ++ [step (!b)] ++ v) at he
  have hg := hall (l.length + p.length)
  rw [← List.rotate_rotate, List.rotate_append_length_eq, List.cons_append, he,
    List.rotate_append_length_eq, List.append_assoc ([step b] ++ u ++ [step (!b)])] at hg
  apply not_geodesic_turn b u (v ++ p) hu _ hg
  have hz : displacement u = 0 := by simp [displacement, hu]
  have hh := congrArg displacement he
  cases b <;> simp [forward, hz] at hd hh ⊢ <;> omega

end Cursor

end RestrictedWreath
