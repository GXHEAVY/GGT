/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Presentation.StablePowers

/-!
# Periodic self-avoiding walks

**Sources.** Aubrun and Bitar,
[Proposition 37 and Theorem 38, pp. 23–24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23),
consider periodic points for the skeleton of self-avoiding walks.
[Krön and Möller, Claim 5](https://doi.org/10.1007/s12188-008-0007-7) minimise displacement
over vertices and positive powers for hyperbolic graph automorphisms. Here we minimise
length over **conjugates** of all positive powers. This gives a self-avoiding period
in a prescribed family of conjugacy classes. Geodesicity requires a separate test.
-/

@[expose] public section

namespace List

/-- A window contained in a full turn of the longer period is a prefix of its rotation. -/
theorem periodicWindow_eq_take_rotate_repeatedWord {α : Type*} (w : List α)
    {i k n : ℕ} (hi : i < w.length) (hn : 0 < n) (hk : k ≤ n * w.length) :
    w.periodicWindow k i = ((replicate n w).flatten.rotate i).take k := by
  let v := (replicate n w).flatten
  have hv : v.length = n * w.length := w.length_repeatedWord n
  have hi' : i < v.length := by rw [hv]; exact hi.trans_le (Nat.le_mul_of_pos_left _ hn)
  have hb := v.periodicWindow_bound v.length hi'
  have he (m : ℕ) : (replicate m v).flatten = (replicate (m * n) w).flatten := by
    rw [← flatten_replicate_replicate, flatten_flatten, map_replicate]
  change _ = (v.rotate i).take k
  have hk' : k ≤ v.length := hv.symm ▸ hk
  rw [← v.periodicWindow_length hi', periodicWindow, periodicWindow, take_take,
    Nat.min_eq_left hk', he, take_drop, take_drop]
  apply congrArg (List.drop i)
  apply w.take_repeatedWord_eq (w.periodicWindow_bound k hi)
  rw [Nat.mul_assoc, ← hv]
  omega

end List

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- A nonempty period is self-avoiding when no nonempty block returns to its start. -/
def IsSelfAvoidingPeriod (w : List (ι × Bool)) : Prop :=
  w ≠ [] ∧ ∀ (m i j : ℕ), i < j → j ≤ m * w.length →
    P.wordProd (((List.replicate m w).flatten.drop i).take (j - i)) ≠ 1

theorem selfAvoidingPeriod_of_minimal_conjugate_powers {w : List (ι × Bool)}
    (hw : w ≠ []) (h : ∀ (n : ℕ), 0 < n → ∀ g : G, IsConj (P.wordProd w ^ n) g →
      w.length ≤ P.wordLength g) : P.IsSelfAvoidingPeriod w := by
  refine ⟨hw, fun m i j hij hj he => ?_⟩
  let k := j - i
  have hk : 0 < k := Nat.sub_pos_of_lt hij
  have hl := List.length_pos_iff.mpr hw
  obtain ⟨a, ha, heq⟩ := w.exists_periodicWindow hij hj (k := k) le_rfl
  rw [heq, show j - i = (w.periodicWindow k a).length from
    (w.length_periodicWindow k ha).symm, List.take_length] at he
  have hex : ∃ n : ℕ, k ≤ n * w.length := ⟨k, Nat.le_mul_of_pos_right _ hl⟩
  let n := Nat.find hex
  have hn : k ≤ n * w.length := Nat.find_spec hex
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hn; omega)
  have hm : (n - 1) * w.length < k :=
    Nat.lt_of_not_le (Nat.find_min hex (show n - 1 < n by omega))
  let v := (List.replicate n w).flatten
  have hv : v.length = n * w.length := w.length_repeatedWord n
  have hac : a ≤ v.length := by rw [hv]; exact ha.le.trans (Nat.le_mul_of_pos_left _ hn')
  have hc : IsConj (P.wordProd w ^ n) (P.wordProd (v.rotate a)) := by
    refine isConj_iff.mpr ⟨(P.wordProd (v.take a))⁻¹, ?_⟩
    rw [P.wordProd_rotate v hac, inv_inv, ← P.wordProd_repeatedWord]
  have hle := h n hn' _ hc
  rw [w.periodicWindow_eq_take_rotate_repeatedWord ha hn' hn] at he
  have hd : P.wordProd (v.rotate a) = P.wordProd ((v.rotate a).drop k) := by
    have hu := P.wordProd_append ((v.rotate a).take k) ((v.rotate a).drop k)
    rw [List.take_append_drop, he, one_mul] at hu
    exact hu
  rw [hd] at hle
  have hb := hle.trans (P.wordLength_wordProd_le _)
  rw [List.length_drop, List.length_rotate, hv] at hb
  rw [Nat.sub_mul, one_mul] at hm
  omega

/-- Every element of infinite order has a positive power conjugate to the product
of a self-avoiding period. -/
theorem exists_selfAvoidingPeriod {g : G} (hg : ¬ IsOfFinOrder g) :
    ∃ (n : ℕ) (w : List (ι × Bool)), 0 < n ∧ IsConj (g ^ n) (P.wordProd w) ∧
      P.IsGeodesic w ∧ P.IsSelfAvoidingPeriod w := by
  classical
  have hex : ∃ l : ℕ, ∃ (n : ℕ) (x : G), 0 < n ∧ IsConj (g ^ n) x ∧ P.wordLength x = l :=
    ⟨_, 1, g ^ (1 : ℕ), one_pos, IsConj.refl _, rfl⟩
  obtain ⟨n, x, hn, hc, hl⟩ := Nat.find_spec hex
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic x
  refine ⟨n, w, hn, hc, hw, P.selfAvoidingPeriod_of_minimal_conjugate_powers ?_ ?_⟩
  · rintro rfl
    obtain ⟨t, ht⟩ := isConj_iff.mp hc.symm
    exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using ht.symm⟩)
  · intro m hm y hy
    rw [← hw.eq, hl]
    apply Nat.find_min' hex
    refine ⟨n * m, y, Nat.mul_pos hn hm, ?_, rfl⟩
    rw [pow_mul]
    exact (hc.pow m).trans hy

theorem exists_selfAvoidingPeriod_iff :
    (∃ w, P.IsSelfAvoidingPeriod w) ↔ ∃ g : G, ¬ IsOfFinOrder g := by
  constructor
  · rintro ⟨w, hw, hs⟩
    refine ⟨P.wordProd w, fun hf => ?_⟩
    obtain ⟨m, hm, he⟩ := hf.exists_pow_eq_one
    have h := hs m 0 _ (Nat.mul_pos hm (List.length_pos_iff.mpr hw)) le_rfl
    rw [List.drop_zero, Nat.sub_zero, ← w.length_repeatedWord m, List.take_length,
      P.wordProd_repeatedWord] at h
    exact h he
  · rintro ⟨g, hg⟩
    obtain ⟨_, w, _, _, _, h⟩ := P.exists_selfAvoidingPeriod hg
    exact ⟨w, h⟩

end Group.Generators
