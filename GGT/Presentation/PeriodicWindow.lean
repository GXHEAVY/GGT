/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.LocalPowers
public import GGT.Growth.WordSphereFinset

/-!
# A finite window test for periodic words

**Source.** Antolín and Ciobanu,
[Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
use cyclic permutations of a long geodesic word to control subwords of its powers.
We allow any period and any window, including a window longer than the period.
The equivalence itself needs no hyperbolicity assumption.
-/

@[expose] public section

namespace List

variable {α : Type*} (w : List α)

/-- The block of length `k` starting at offset `i` in a periodic word.
For an offset in the first copy there are enough letters in `k + 1` copies. -/
def periodicWindow (k i : ℕ) : List α :=
  (((replicate (k + 1) w).flatten).drop i).take k

theorem length_repeatedWord (m : ℕ) : (replicate m w).flatten.length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [replicate_succ, flatten_cons, length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem periodicWindow_bound (k : ℕ) {i : ℕ} (hi : i < w.length) :
    i + k ≤ (k + 1) * w.length := by
  have := Nat.mul_le_mul_left k (show 1 ≤ w.length by omega)
  rw [Nat.succ_mul]
  omega

theorem length_periodicWindow (k : ℕ) {i : ℕ} (hi : i < w.length) :
    (w.periodicWindow k i).length = k := by
  apply length_take_of_le
  rw [length_drop, length_repeatedWord]
  have := w.periodicWindow_bound k hi
  omega

/-- Two finite powers agree on every common prefix. -/
theorem take_repeatedWord_eq {m n j : ℕ} (hm : j ≤ m * w.length) (hn : j ≤ n * w.length) :
    (replicate m w).flatten.take j = (replicate n w).flatten.take j := by
  have aux (a b : ℕ) (h : j ≤ a * w.length) :
      (replicate (a + b) w).flatten.take j = (replicate a w).flatten.take j := by
    rw [replicate_add, flatten_append, take_append_of_le_length]
    rwa [length_repeatedWord]
  rw [← aux m n hm, Nat.add_comm m n, aux n m hn]

/-- Any nonempty block of length at most `k` in any finite repetition occurs as
a prefix of one of the windows starting in the first period. -/
theorem exists_periodicWindow {m i j k : ℕ} (hij : i < j) (hj : j ≤ m * w.length)
    (hk : j - i ≤ k) :
    ∃ a < w.length, ((replicate m w).flatten.drop i).take (j - i) =
      (w.periodicWindow k a).take (j - i) := by
  induction m generalizing i j with
  | zero => simp at hj; omega
  | succ m ih =>
    rw [Nat.succ_mul] at hj
    by_cases hi : i < w.length
    · refine ⟨i, hi, ?_⟩
      have hb := w.periodicWindow_bound k hi
      rw [periodicWindow, take_take, Nat.min_eq_left hk, take_drop, take_drop,
        Nat.add_sub_of_le hij.le, w.take_repeatedWord_eq (m := m + 1) (n := k + 1)
          (by rw [Nat.succ_mul]; exact hj) (by omega)]
    · obtain ⟨a, ha, h⟩ := ih (i := i - w.length) (j := j - w.length)
        (by omega) (by omega) (by omega)
      rw [show j - w.length - (i - w.length) = j - i by omega] at h
      refine ⟨a, ha, ?_⟩
      rw [replicate_succ, flatten_cons, drop_append, drop_eq_nil_of_le (by omega), nil_append]
      exact h

end List

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- Every prefix of a shortest word is shortest. -/
theorem IsGeodesic.take {P : Generators G ι} {u : List (ι × Bool)} (hu : P.IsGeodesic u)
    (n : ℕ) : P.IsGeodesic (u.take n) := by
  have h := P.wordLength_mul_le (P.wordProd (u.take n)) (P.wordProd (u.drop n))
  rw [← wordProd_append, List.take_append_drop, hu.eq] at h
  have h' := P.wordLength_wordProd_le (u.drop n)
  rw [List.length_drop] at h'
  apply Nat.le_antisymm (P.wordLength_wordProd_le _)
  rw [List.length_take]
  omega

/-- For each starting position in one period it suffices to test the full window. -/
theorem hasLocalPowers_iff_windows (k : ℕ) (w : List (ι × Bool)) :
    P.HasLocalPowers k w ↔
      ∀ i < w.length, P.wordLength (P.wordProd (w.periodicWindow k i)) = k := by
  constructor
  · intro h i hi
    have ht := h (k + 1) i (i + k) (Nat.le_add_right _ _) (w.periodicWindow_bound k hi)
      (by omega)
    rwa [Nat.add_sub_cancel_left] at ht
  · intro h m i j hij hj hk
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨a, ha, he⟩ := w.exists_periodicWindow hlt hj hk
    have hg : P.IsGeodesic (w.periodicWindow k a) := by
      rw [IsGeodesic, h a ha, w.length_periodicWindow k ha]
    rw [he, (hg.take _).eq, List.length_take, w.length_periodicWindow k ha, Nat.min_eq_left hk]

/-- Starting positions in a period whose next k letters form a shortest word. -/
noncomputable def geodesicOffsets (k : ℕ) (w : List (ι × Bool)) : Finset ℕ :=
  (Finset.range w.length).filter fun i ↦ P.wordLength (P.wordProd (w.periodicWindow k i)) = k

theorem mem_geodesicOffsets {k i : ℕ} {w : List (ι × Bool)} :
    i ∈ P.geodesicOffsets k w ↔
      i < w.length ∧ P.wordLength (P.wordProd (w.periodicWindow k i)) = k := by
  simp [geodesicOffsets]

theorem geodesicOffsets_eq_range_iff (k : ℕ) (w : List (ι × Bool)) :
    P.geodesicOffsets k w = Finset.range w.length ↔ P.HasLocalPowers k w := by
  simp [geodesicOffsets, Finset.filter_eq_self, hasLocalPowers_iff_windows]

variable [Fintype ι] [DecidableEq G]

/-- Compute the offsets by testing membership of the product in the sphere of radius k. -/
def windowOffsets (k : ℕ) (w : List (ι × Bool)) : Finset ℕ :=
  let s := P.wordSphereFinset k
  (Finset.range w.length).filter fun i ↦ P.wordProd (w.periodicWindow k i) ∈ s

theorem windowOffsets_eq (k : ℕ) (w : List (ι × Bool)) :
    P.windowOffsets k w = P.geodesicOffsets k w := by
  ext
  simp [windowOffsets, geodesicOffsets]

theorem windowOffsets_eq_range_iff (k : ℕ) (w : List (ι × Bool)) :
    P.windowOffsets k w = Finset.range w.length ↔ P.HasLocalPowers k w := by
  rw [windowOffsets_eq, geodesicOffsets_eq_range_iff]

end Group.Generators
