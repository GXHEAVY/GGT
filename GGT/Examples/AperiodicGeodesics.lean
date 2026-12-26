/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Presentation.PeriodicWalk
public import GGT.Examples.BaumslagSolitar
public import GGT.Growth.LampPowers
public import GGT.Growth.LampTravel
public import GGT.Growth.UnitStepLength

/-!
# Obstructions to a periodic geodesic

**Sources.** Aubrun and Bitar, [Proposition 37][prop] and [Theorem 72][thm],
consider shortest representatives of length-minimising powers and periodic
geodesics. We give examples in two explicit groups and prove that finitely
many conjugacy classes rule out every nonempty geodesic period. The existence
of a torsion-free, two-generated group with two conjugacy classes is external,
from [Osin, Corollary 1.2][osin]. [De Cornulier and Tessera, p. 463][ct]
already use this example to exclude undistorted infinite cyclic subgroups.

[prop]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23
[thm]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=39
[osin]: https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p01-p.pdf#page=3
[ct]: https://msp.org/gt/2008/12-1/gt-v12-n1-p11-p.pdf#page=3
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- Two distinct conjugate powers force zero speed. -/
theorem stableWordLength_eq_zero_of_isConj_pow {g : G} {i j : ℕ} (hne : i ≠ j)
    (hc : IsConj (g ^ i) (g ^ j)) : P.stableWordLength g = 0 := by
  obtain ⟨t, ht⟩ := isConj_iff.mp hc
  have h := P.stableWordLength_conj (g ^ i) t
  rw [ht, stableWordLength_pow, stableWordLength_pow] at h
  by_contra hn
  exact hne (Nat.cast_injective (mul_right_cancel₀ hn h.symm))

theorem stableWordLength_eq_zero_of_finite_conjClasses [Finite (ConjClasses G)] (g : G) :
    P.stableWordLength g = 0 := by
  obtain ⟨i, j, hij, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ConjClasses.mk (g ^ n))
  exact P.stableWordLength_eq_zero_of_isConj_pow hij (ConjClasses.mk_eq_mk_iff_isConj.mp he)

/-- In a group with finitely many conjugacy classes the geodesic skeleton has
no periodic point, for any generating family. -/
theorem no_periodic_geodesic_of_finite_conjClasses [Finite (ConjClasses G)]
    {w : List (ι × Bool)} (hw : w ≠ []) : ¬ ∀ k, P.HasLocalPowers k w := by
  rw [← P.stableWordLength_eq_length_iff_all_windows,
    P.stableWordLength_eq_zero_of_finite_conjClasses]
  exact (Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)).ne

/-- With an element of infinite order and finitely many conjugacy classes,
the skeleton has a periodic point but the geodesic skeleton has none. -/
theorem periodic_selfAvoiding_without_periodic_geodesic [Finite (ConjClasses G)]
    (hg : ∃ g : G, ¬ IsOfFinOrder g) :
    (∃ w, P.IsSelfAvoidingPeriod w) ∧ ¬ ∃ w, w ≠ [] ∧ ∀ k, P.HasLocalPowers k w :=
  ⟨P.exists_selfAvoidingPeriod_iff.mpr hg, by
    rintro ⟨w, hw, ht⟩
    exact P.no_periodic_geodesic_of_finite_conjClasses hw ht⟩

end Group.Generators

namespace BaumslagSolitar

local notation "P" => generators 1 2
local notation "x" => a 1 2

/-- In BS(1,2) the first positive power minimises length. -/
theorem a_minimal_power : (P).wordLength x = 1 ∧
    ∀ n : ℕ, 0 < n → (P).wordLength x ≤ (P).wordLength (x ^ n) := by
  have h (n : ℕ) (hn : 0 < n) : 1 ≤ (P).wordLength (x ^ n) := by
    apply Nat.pos_of_ne_zero
    intro he
    exact a_infinite 1 2 (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, (P).wordLength_eq_zero_iff.mp he⟩)
  have he : (P).wordLength x = 1 := by
    apply le_antisymm
    · simpa [generators] using (P).wordLength_wordProd_le [(false, true)]
    · simpa using h 1 one_pos
  exact ⟨he, fun n hn => he.le.trans (h n hn)⟩

/-- No representative of any positive power of the base generator repeats
geodesically, including shortest words for a length-minimising power. -/
theorem a_no_geodesic_period {n : ℕ} (hn : 0 < n) {w : List (Bool × Bool)}
    (hw : (P).wordProd w = x ^ n) :
    ¬ ∀ m : ℕ, (P).IsGeodesic (List.replicate m w).flatten := by
  have he : HNNExtension.t * x * HNNExtension.t⁻¹ = x ^ (2 : ℕ) := by
    simpa using relation 1 2
  have hl : 0 < w.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    exact a_infinite 1 2 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hw.symm⟩)
  rw [← (P).stableWordLength_eq_length_iff, hw, Group.Generators.stableWordLength_pow,
    (P).stableWordLength_eq_zero_of_conjugation he (by decide), mul_zero]
  exact (Nat.cast_pos.mpr hl).ne

/-- The one-letter period avoids itself, even though some repetition shortens. -/
theorem a_singleton_period :
    (P).IsSelfAvoidingPeriod [(false, true)] ∧
      ¬ ∀ m : ℕ, (P).IsGeodesic (List.replicate m [(false, true)]).flatten := by
  have he : (P).wordProd [(false, true)] = x := by simp [generators]
  refine ⟨(P).selfAvoidingPeriod_of_minimal_conjugate_powers (by decide) ?_,
    a_no_geodesic_period (n := 1) one_pos (by rw [he, pow_one])⟩
  intro n hn y h
  apply Nat.pos_of_ne_zero
  intro hy
  rw [he, (P).wordLength_eq_zero_iff.mp hy] at h
  obtain ⟨t, ht⟩ := isConj_iff.mp h.symm
  exact a_infinite 1 2 (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using ht.symm⟩)

end BaumslagSolitar

namespace RestrictedWreath

open Multiplicative

local notation "P" => generators Int.unitStep Int.unitStep

/-- Walk one step, adjust a lamp, then walk back. -/
def singleTrip : List ((Unit ⊕ Unit) × Bool) :=
  [(.inr (), true), (.inl (), true), (.inr (), false)]

/-- The first positive power uniquely minimises length. -/
theorem singleTrip_power_length (n : ℕ) :
    (P).wordLength ((P).wordProd singleTrip ^ (n + 1)) = n + 3 := by
  let q := ofAdd (1 : ℤ)
  have he : (P).wordProd singleTrip = lamp _ _ q q := by
    change (P).wordProd ([(.inr (), true)] ++ [(.inl (), true)] ++ [(.inr (), false)]) = _
    rw [Group.Generators.wordProd_append, Group.Generators.wordProd_append]
    simp [generators, Int.unitStep, q, move_lamp]
  have hp : ((P).wordProd singleTrip).val.right = 1 := by rw [he, lamp_right]
  have hm : lampMass ((P).wordProd singleTrip) = 1 := by
    rw [he, lampMass, finsum_eq_single _ q (by intro i hi; simp [hi])]
    simp [q]
  have hl : ((P).wordProd singleTrip).val.left q ≠ 1 := by simp [he, q]
  have h := lampMass_add_roundTrip_le_wordLength Int.unitStep _ hp hl
  rw [hm, Int.unitStep_length] at h
  have hg : (P).wordLength ((P).wordProd singleTrip) = 3 :=
    le_antisymm ((P).wordLength_wordProd_le _) h
  rw [wordLength_pow_succ Int.unitStep _ hp, hg, hm, mul_one, add_comm]

theorem singleTrip_infinite : ¬ IsOfFinOrder ((P).wordProd singleTrip) := by
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := singleTrip_power_length m
  rw [he, Group.Generators.wordLength_one] at this
  omega

/-- A shortest word with a two-letter return across the first seam. -/
theorem singleTrip_backtracks :
    (P).IsGeodesic singleTrip ∧
      (P).wordProd (((singleTrip ++ singleTrip).drop 2).take 2) = 1 := by
  constructor
  · simpa [Group.Generators.IsGeodesic, singleTrip] using singleTrip_power_length 0
  · change (P).wordProd [(.inr (), false), (.inr (), true)] = 1
    simp [Group.Generators.wordProd_cons]

theorem singleTrip_not_selfAvoiding : ¬ (P).IsSelfAvoidingPeriod singleTrip :=
  fun h => h.2 2 2 4 (by decide) (by decide) singleTrip_backtracks.2

end RestrictedWreath
