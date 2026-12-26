/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# A sparse sequence of large prime orders with bounded observations

**Source.** Mathlib's [PartrecCode][source] supplies `exists_code` and the
bounded evaluator `evaln` with monotonicity, soundness and completeness.
We assign zero to a program that fails to finish some required input, and
a prime larger than its first successful bound and all outputs otherwise.
The approximation may replace a prime by zero only when that prime exceeds
the observation length.

[source]: https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean
-/

@[expose] public section

namespace SparseOrders

open Nat.Partrec

/-- A code occurs at arbitrarily large indices by varying the second coordinate. -/
def program (n : ℕ) : Code := Denumerable.ofNat Code n.unpair.1

/-- At this bound every required input returns a value. -/
def ready (n k : ℕ) : Bool :=
  (List.range (4 * n + 6)).all fun j ↦ (Code.evaln k (program n) j).isSome

theorem ready_iff (n k : ℕ) :
    ready n k = true ↔ ∀ j ≤ 4 * n + 5, ∃ x, x ∈ Code.evaln k (program n) j := by
  simp only [ready, List.all_eq_true, List.mem_range, Option.isSome_iff_exists,
    Option.mem_def, Nat.lt_succ_iff]

theorem ready_mono {n k l : ℕ} (h : ready n k = true) (hl : k ≤ l) :
    ready n l = true := by
  rw [ready_iff] at h ⊢
  intro j hj
  obtain ⟨x, hx⟩ := h j hj
  exact ⟨x, Code.evaln_mono hl hx⟩

def output (n k j : ℕ) : ℕ := (Code.evaln k (program n) j).getD 0

def bound (n k : ℕ) : ℕ :=
  max n (max k ((Finset.range (4 * n + 6)).sup (output n k)))

/-- The first prime strictly above the index, evaluation bound and all outputs. -/
def primeAt (n k : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (bound n k + 1))

theorem primeAt_prime (n k : ℕ) : Nat.Prime (primeAt n k) :=
  (Nat.find_spec (Nat.exists_infinite_primes _)).2

theorem bound_lt_primeAt (n k : ℕ) : bound n k < primeAt n k :=
  (Nat.find_spec (Nat.exists_infinite_primes _)).1

open scoped Classical in
/-- Zero records failure to finish the finite set of inputs at any bound. -/
noncomputable def orders (n : ℕ) : ℕ :=
  if h : ∃ k, ready n k = true then primeAt n (Nat.find h) else 0

/-- Test bound `L` first. On success the least successful bound is at most `L`. -/
def approx (n L : ℕ) : ℕ :=
  if h : ready n L = true then
    primeAt n (Nat.find (show ∃ k, ready n k = true from ⟨L, h⟩))
  else 0

theorem approx_spec (n L : ℕ) :
    approx n L = orders n ∨ (approx n L = 0 ∧ L < orders n) := by
  by_cases h : ∃ k, ready n k = true
  · rw [orders, dite_eq_left h, approx]
    split
    · exact Or.inl rfl
    · rename_i hn
      refine Or.inr ⟨rfl, ?_⟩
      have hl : L < Nat.find h := lt_of_not_ge (fun he ↦ hn (ready_mono (Nat.find_spec h) he))
      exact hl.trans ((le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt
        (bound_lt_primeAt n (Nat.find h)))
  · have hn : ready n L ≠ true := fun he ↦ h ⟨L, he⟩
    exact Or.inl (by rw [orders, dite_eq_right h, approx, dite_eq_right hn])

private theorem ready_of_total (n : ℕ) (F : ℕ → ℕ) (hF : (program n).eval = F) :
    ∃ k, ready n k = true := by
  have h (j : ℕ) : ∃ k, F j ∈ Code.evaln k (program n) j := by
    rw [← Code.evaln_complete, hF]
    exact Part.mem_some _
  choose k hk using h
  refine ⟨(Finset.range (4 * n + 6)).sup k, (ready_iff _ _).mpr ?_⟩
  intro j hj
  have hle : k j ≤ (Finset.range (4 * n + 6)).sup k :=
    Finset.le_sup (f := k) (Finset.mem_range.mpr (by omega))
  exact ⟨_, Code.evaln_mono hle (hk j)⟩

private theorem output_eq {n k : ℕ} (h : ready n k = true)
    (F : ℕ → ℕ) (hF : (program n).eval = F) {j : ℕ} (hj : j ≤ 4 * n + 5) :
    output n k j = F j := by
  obtain ⟨x, hx⟩ := (ready_iff _ _).mp h j hj
  have hs := Code.evaln_sound hx
  rw [hF] at hs
  have he : x = F j := Part.mem_unique hs (Part.mem_some _)
  rw [output, Option.mem_def.mp hx, he]
  rfl

/-- Every total computable window length function is beaten on arbitrarily large
prime-order coordinates, simultaneously for every possible shorter period. -/
theorem sparse (F : ℕ → ℕ) (hF : Computable F) (r : ℕ) :
    ∃ n, Nat.Prime (orders n) ∧ r < orders n ∧ ∀ j ≤ 4 * n + 5, F j < orders n := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hF.partrec)
  let n := Nat.pair (Encodable.encode c) r
  have hn : r ≤ n := Nat.right_le_pair _ _
  have he : (program n).eval = F := by
    rw [program, show n = Nat.pair _ _ from rfl, Nat.unpair_pair, Denumerable.ofNat_encode]
    exact hc
  have h := ready_of_total n F he
  refine ⟨n, ?_⟩
  rw [orders, dite_eq_left h]
  refine ⟨primeAt_prime _ _, (hn.trans (le_max_left _ _)).trans_lt (bound_lt_primeAt _ _), ?_⟩
  intro j hj
  rw [← output_eq (Nat.find_spec h) F he hj]
  have hl : output n (Nat.find h) j ≤ (Finset.range (4 * n + 6)).sup (output n (Nat.find h)) :=
    Finset.le_sup (f := output n (Nat.find h)) (Finset.mem_range.mpr (by omega))
  exact ((hl.trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt (bound_lt_primeAt _ _)

end SparseOrders
