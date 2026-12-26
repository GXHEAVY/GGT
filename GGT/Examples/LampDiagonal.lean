/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampDelay
public import Mathlib.Computability.PartrecCode

/-!
# One cursor group for a countable family of tests

**Source.** Mathlib's [PartrecCode][source] (lines 1047–1055)
proves countability of the total computable functions on the naturals. We
use a set-theoretic enumeration. A cursor group meeting the resulting prime
order bounds yields a single generating family for which every computable
window length function misses arbitrarily long examples.

[source]: https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean#L1047-L1055
-/

@[expose] public section

namespace RestrictedWreath.LampOrbit

/-- Take the maximum of the first `L + 1` functions evaluated at `L`. -/
def diagonalWindow (f : ℕ → ℕ → ℕ) (L : ℕ) : ℕ :=
  (Finset.range (L + 1)).sup fun i ↦ f i L

variable {Q κ : Type*} [Group Q] [Finite κ] (B : Group.Generators Q κ)

local notation "P" => generators Int.unitStep B

section Family

variable (f : ℕ → ℕ → ℕ)
  (h : ∀ n : ℕ, ∃ g : Q, orderOf g = delayPrime (diagonalWindow f) n ∧
    B.wordLength g ≤ 4 * n + 4)

include h

/-- One period of length `L` passes all the tests with indices at most `L`. -/
theorem exists_delayed_simultaneous (r : ℕ) :
    ∃ w : List ((Unit ⊕ κ) × Bool), r < w.length ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      (∀ i ≤ w.length, (P).HasLocalPowers (f i w.length) w) ∧
      ∃ k, ¬ (P).HasLocalPowers k w := by
  obtain ⟨w, hr, hs, hw, he⟩ := exists_delayed B (diagonalWindow f) h r
  refine ⟨w, hr, hs, ?_, he⟩
  intro i hi
  have hl : f i w.length ≤ diagonalWindow f w.length :=
    Finset.le_sup (f := fun j ↦ f j w.length) (Finset.mem_range.mpr (by omega))
  exact fun m a b hab hb hk ↦ hw m a b hab hb (hk.trans hl)

theorem exists_delayed_family (i r : ℕ) :
    ∃ w : List ((Unit ⊕ κ) × Bool), r < w.length ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      (P).HasLocalPowers (f i w.length) w ∧ ∃ k, ¬ (P).HasLocalPowers k w := by
  obtain ⟨w, hr, hs, hw, he⟩ := exists_delayed_simultaneous B f h (max i r)
  exact ⟨w, (le_max_right _ _).trans_lt hr, hs, hw i ((le_max_left _ _).trans hr.le), he⟩

end Family

theorem countable_tests :
    ∃ f : ℕ → ℕ → ℕ, ∀ F : ℕ → ℕ, Computable F → ∃ i, f i = F := by
  let : Nonempty {F : ℕ → ℕ // Computable F} := ⟨⟨id, Computable.id⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {F : ℕ → ℕ // Computable F}
  refine ⟨fun i ↦ (e i).val, ?_⟩
  intro F hF
  obtain ⟨i, hi⟩ := he ⟨F, hF⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- A noncomputable upper bound which eventually dominates each computable test. -/
noncomputable def universalWindow : ℕ → ℕ := diagonalWindow countable_tests.choose

variable (h : ∀ n : ℕ, ∃ g : Q, orderOf g = delayPrime universalWindow n ∧
    B.wordLength g ≤ 4 * n + 4)

include h

theorem exists_delayed_computable (F : ℕ → ℕ) (hF : Computable F) (r : ℕ) :
    ∃ w : List ((Unit ⊕ κ) × Bool), r < w.length ∧
      (P).stableWordLength ((P).wordProd w) = 1 ∧
      (P).HasLocalPowers (F w.length) w ∧ ∃ k, ¬ (P).HasLocalPowers k w := by
  obtain ⟨i, rfl⟩ := countable_tests.choose_spec F hF
  exact exists_delayed_family B _ h i r

theorem exists_delayed_computable_small_ratio (F : ℕ → ℕ) (hF : Computable F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List ((Unit ⊕ κ) × Bool), 0 < w.length ∧ (P).HasLocalPowers (F w.length) w ∧
      (P).stableWordLength ((P).wordProd w) / w.length < ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  obtain ⟨w, hw, hs, hpass, _⟩ := exists_delayed_computable B h F hF r
  have hpos : 0 < w.length := by omega
  refine ⟨w, hpos, hpass, ?_⟩
  rw [hs, div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ hε).mp (hr.trans (Nat.cast_lt.mpr hw))

end RestrictedWreath.LampOrbit
