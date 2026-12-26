/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.Examples.AperiodicGeodesics
meta import GGT.Examples.AperiodicGeodesics

/-!
# Separating self-avoidance from geodesicity

**Source.** Aubrun and Bitar, [Proposition 37 and Theorem 38][prop], ask how
a minimal power controls the resulting periodic walk. The tests distinguish
the two conclusions and check an obstruction to the criterion in
[Theorem 72][thm].

[prop]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23
[thm]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=39
-/

open RestrictedWreath

set_option linter.hashCommand false

#guard (((singleTrip ++ singleTrip).drop 2).take 2) == [(.inr (), false), (.inr (), true)]

example :
    let P := generators Int.unitStep Int.unitStep
    let g := P.wordProd singleTrip
    ¬ IsOfFinOrder g ∧ (∀ n : ℕ, 0 < n → P.wordLength g ≤ P.wordLength (g ^ n)) ∧
      P.IsGeodesic singleTrip ∧ ¬ P.IsSelfAvoidingPeriod singleTrip := by
  intro P g
  refine ⟨singleTrip_infinite, ?_, singleTrip_backtracks.1, singleTrip_not_selfAvoiding⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : P.wordLength g = 3 := by simpa using singleTrip_power_length 0
  rw [h, singleTrip_power_length]
  omega

example :
    let P := BaumslagSolitar.generators 1 2
    let w := [(false, true)]
    P.IsSelfAvoidingPeriod w ∧ ∃ k, ¬ P.HasLocalPowers k w := by
  intro P w
  have h := BaumslagSolitar.a_singleton_period
  refine ⟨h.1, ?_⟩
  rw [← not_forall, ← P.stableWordLength_eq_length_iff_all_windows,
    P.stableWordLength_eq_length_iff]
  exact h.2

example {G ι : Type*} [Group G] [Finite (ConjClasses G)] (P : Group.Generators G ι)
    (x : G) (hx : ¬ IsOfFinOrder x) :
    (∃ w, P.IsSelfAvoidingPeriod w) ∧ ∀ w, w ≠ [] → ∃ k, ¬ P.HasLocalPowers k w := by
  obtain ⟨hw, h⟩ := P.periodic_selfAvoiding_without_periodic_geodesic ⟨x, hx⟩
  exact ⟨hw, fun w hn => not_forall.mp (fun hall => h ⟨w, hn, hall⟩)⟩
