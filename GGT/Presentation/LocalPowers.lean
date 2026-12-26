/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.LocalGeodesic
public import GGT.Presentation.Shortcut
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Infinite order from a local word test

**Source.** Touikan,
[Theorem 3.8.4](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
motivates the local-to-global estimate. We apply the discrete bound to all
repetitions of a signed word in the specified generators.
-/

@[expose] public section

namespace Group.Generators

open Metric

variable {G ι : Type*} [Group G] (P : Generators G ι) {δ : ℝ} {r : ℕ}
  {w : List (ι × Bool)}

/-- Every contiguous block of length at most k, including blocks that cross
the join between two copies, is geodesic. -/
def HasLocalPowers (k : ℕ) (w : List (ι × Bool)) : Prop :=
  ∀ m i j : ℕ, i ≤ j → j ≤ m * w.length → j - i ≤ k →
    P.wordLength (P.wordProd (((List.replicate m w).flatten.drop i).take (j - i))) = j - i

/-- Repeating a locally geodesic word loses at most half the length. -/
theorem length_pow_of_local (h : let := P.normedGroup; HasGromovProductBound G δ)
    (hr : 4 * δ < r) (hw : P.HasLocalPowers (2 * r) w) (m : ℕ) :
    m * w.length ≤ 2 * P.wordLength (P.wordProd w ^ m) ∧
    P.wordLength (P.wordProd w ^ m) ≤ m * w.length := by
  let := P.normedGroup
  let u := (List.replicate m w).flatten
  have hu : u.length = m * w.length ∧ P.wordProd u = P.wordProd w ^ m := by
    unfold u
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, wordProd_append,
        ih.1, ih.2, Nat.succ_mul, pow_succ', Nat.add_comm, and_self]
  have he := h.local_geodesic_bound hr (fun i ↦ P.wordProd (u.take i))
    (n := m * w.length) (fun i j hij hj hk ↦ by
      rw [P.dist_prefix u hij, show P.wordLength _ = j - i from hw m i j hij hj hk])
    (Nat.zero_le _) le_rfl
  rw [Nat.sub_zero, ← hu.1, List.take_length, List.take_zero, wordProd_nil] at he
  change (u.length : ℝ) ≤ 2 * (P.wordLength (1⁻¹ * P.wordProd u) : ℝ) at he
  rw [inv_one, one_mul] at he
  rw [← hu.1, ← hu.2]
  exact ⟨by exact_mod_cast he, P.wordLength_wordProd_le u⟩

theorem infinite_order_of_local (h : let := P.normedGroup; HasGromovProductBound G δ)
    (hr : 4 * δ < r) (hw : P.HasLocalPowers (2 * r) w) (hne : w ≠ []) :
    ¬ IsOfFinOrder (P.wordProd w) := by
  rintro hf
  obtain ⟨m, hm, he⟩ := hf.exists_pow_eq_one
  have hle := (P.length_pow_of_local h hr hw m).1
  rw [he, wordLength_one, mul_zero] at hle
  exact (Nat.mul_pos hm (List.length_pos_iff.mpr hne)).not_ge hle

end Group.Generators
