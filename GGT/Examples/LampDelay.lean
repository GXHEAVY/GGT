/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampOrbit
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Delaying a failed window test using short elements of large prime order

**Source.** Button, [proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11),
uses elements of arbitrarily large prime order in the second Houghton group.
Here we prescribe the orders in terms of a function on period lengths. A
shortest cursor element of order `p` is no longer than any nonidentity power
when `p` is prime. The finite orbit construction then applies.
-/

@[expose] public section

namespace RestrictedWreath.LampOrbit

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "P" => generators Int.unitStep B

/-- Reduce to the shortest element of the prescribed prime order. -/
theorem short_prime_word (g : Q) (hp : Nat.Prime (orderOf g)) :
    ∃ u : List (κ × Bool), u.length ≤ B.wordLength g ∧ 0 < u.length ∧
      orderOf (B.wordProd u) = orderOf g ∧
      ∀ k : ℕ, 0 < k → k < orderOf g → u.length ≤ B.wordLength (B.wordProd u ^ k) := by
  classical
  have hex : ∃ n : ℕ, ∃ q : Q, orderOf q = orderOf g ∧ B.wordLength q = n :=
    ⟨_, g, rfl, rfl⟩
  obtain ⟨q, hq, hlen⟩ := Nat.find_spec hex
  obtain ⟨u, hu, rfl⟩ := B.exists_isGeodesic q
  rw [hu.eq] at hlen
  refine ⟨u, ?_, ?_, hq, ?_⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨g, rfl, rfl⟩
  · by_contra! h
    have h₀ : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [h₀, Group.Generators.wordProd_nil, orderOf_one] at hq
    exact hp.ne_one hq.symm
  · intro k hk hkp
    have hco : (orderOf (B.wordProd u)).Coprime k := by
      rw [hq]
      exact hp.coprime_iff_not_dvd.mpr (fun hd ↦ hkp.not_ge (Nat.le_of_dvd hk hd))
    rw [hlen]
    exact Nat.find_min' hex ⟨_, hco.orderOf_pow.trans hq, rfl⟩

/-- Prescribe an order above the index and every requested window length through
the given bound. The prescription does not require `F` to be monotone. -/
noncomputable def delayPrime (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (max n ((Finset.range (4 * n + 6)).sup F) + 1))

theorem delayPrime_prime (F : ℕ → ℕ) (n : ℕ) : Nat.Prime (delayPrime F n) :=
  (Nat.find_spec (Nat.exists_infinite_primes _)).2

theorem lt_delayPrime (F : ℕ → ℕ) (n : ℕ) : n < delayPrime F n :=
  lt_of_le_of_lt (le_max_left _ _) (Nat.find_spec (Nat.exists_infinite_primes _)).1

theorem window_lt_delayPrime (F : ℕ → ℕ) (n j : ℕ) (hj : j ≤ 4 * n + 5) :
    F j < delayPrime F n := by
  have h : F j ≤ (Finset.range (4 * n + 6)).sup F :=
    Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega))
  exact lt_of_le_of_lt (h.trans (le_max_right _ _))
    (Nat.find_spec (Nat.exists_infinite_primes _)).1

variable [Finite κ] (F : ℕ → ℕ)

section Sparse

variable (h : ∀ r : ℕ, ∃ (n : ℕ) (g : Q), Nat.Prime (orderOf g) ∧
  r < orderOf g ∧ B.wordLength g ≤ 4 * n + 4 ∧ ∀ j ≤ 4 * n + 5, F j < orderOf g)

include h

/-- Finite balls rule out bounded lengths of the chosen prime-order words. The
period formed from such a word has speed one and an exact, late first failure. -/
theorem exists_delayed_sparse_prime_period (r : ℕ) :
    ∃ (w : List ((Unit ⊕ κ) × Bool)) (p : ℕ),
      r < w.length ∧ Nat.Prime p ∧ F w.length < p ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      ∀ k, (P).HasLocalPowers k w ↔ k ≤ p * w.length := by
  obtain ⟨n, hn⟩ := ((B.finite_wordBall r).image orderOf).bddAbove
  obtain ⟨N, g, hp, hg, hb, hF⟩ := h n
  obtain ⟨u, hu, hpos, ho, hs⟩ := short_prime_word B g hp
  have hl : r < u.length := by
    by_contra! hle
    have hm := hn (show orderOf (B.wordProd u) ∈ orderOf '' {x | B.wordLength x ≤ r} from
      ⟨_, (B.wordLength_wordProd_le u).trans hle, rfl⟩)
    rw [ho] at hm
    exact hg.not_ge hm
  have hc : B.wordProd u ^ orderOf g = 1 := by rw [← ho, pow_orderOf_eq_one]
  refine ⟨period u, orderOf g, ?_, hp, ?_, stableWordLength_period B hp.two_le hpos hc hs,
    hasLocalPowers_iff B hp.two_le hpos hc hs⟩
  · rw [length_period]
    omega
  · exact hF _ (by rw [length_period]; omega)

/-- Periods longer than any specified bound pass the prescribed window but
fail at some subsequent length. -/
theorem exists_delayed_sparse (r : ℕ) :
    ∃ w : List ((Unit ⊕ κ) × Bool), r < w.length ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      (P).HasLocalPowers (F w.length) w ∧ ∃ k, ¬ (P).HasLocalPowers k w := by
  obtain ⟨w, p, hr, _, hf, hs, ht⟩ := exists_delayed_sparse_prime_period B F h r
  exact ⟨w, hr, hs, (ht _).mpr (hf.le.trans (Nat.le_mul_of_pos_right _ (by omega))),
    p * w.length + 1, by rw [ht]; omega⟩

/-- The same prescribed test passes with arbitrarily small speed relative to period length. -/
theorem exists_delayed_sparse_small_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List ((Unit ⊕ κ) × Bool), 0 < w.length ∧ (P).HasLocalPowers (F w.length) w ∧
      (P).stableWordLength ((P).wordProd w) / w.length < ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  obtain ⟨w, hw, hs, hpass, _⟩ := exists_delayed_sparse B F h r
  have hpos : 0 < w.length := by omega
  refine ⟨w, hpos, hpass, ?_⟩
  rw [hs, div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ hε).mp (hr.trans (Nat.cast_lt.mpr hw))

end Sparse

variable (h : ∀ n : ℕ, ∃ g : Q, orderOf g = delayPrime F n ∧ B.wordLength g ≤ 4 * n + 4)

include h

omit [Finite κ] in
private theorem sparse_of_prescribed (r : ℕ) :
    ∃ (n : ℕ) (g : Q), Nat.Prime (orderOf g) ∧ r < orderOf g ∧
      B.wordLength g ≤ 4 * n + 4 ∧ ∀ j ≤ 4 * n + 5, F j < orderOf g := by
  obtain ⟨g, hg, hb⟩ := h r
  refine ⟨r, g, ?_⟩
  rw [hg]
  exact ⟨delayPrime_prime F r, lt_delayPrime F r, hb, window_lt_delayPrime F r⟩

/-- Finite balls rule out bounded lengths of the chosen prime-order words. The
period formed from such a word has speed one and an exact, late first failure. -/
theorem exists_delayed_prime_period (r : ℕ) :
    ∃ (w : List ((Unit ⊕ κ) × Bool)) (p : ℕ),
      r < w.length ∧ Nat.Prime p ∧ F w.length < p ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      ∀ k, (P).HasLocalPowers k w ↔ k ≤ p * w.length :=
  exists_delayed_sparse_prime_period B F (sparse_of_prescribed B F h) r

/-- Periods longer than any specified bound pass the prescribed window but
fail at some subsequent length. -/
theorem exists_delayed (r : ℕ) :
    ∃ w : List ((Unit ⊕ κ) × Bool), r < w.length ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      (P).HasLocalPowers (F w.length) w ∧ ∃ k, ¬ (P).HasLocalPowers k w :=
  exists_delayed_sparse B F (sparse_of_prescribed B F h) r

/-- The same prescribed test passes with arbitrarily small speed relative to period length. -/
theorem exists_delayed_small_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List ((Unit ⊕ κ) × Bool), 0 < w.length ∧ (P).HasLocalPowers (F w.length) w ∧
      (P).stableWordLength ((P).wordProd w) / w.length < ε :=
  exists_delayed_sparse_small_ratio B F (sparse_of_prescribed B F h) hε

end RestrictedWreath.LampOrbit
