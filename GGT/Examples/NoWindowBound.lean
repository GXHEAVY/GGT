/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.DelayedWordProblem
public import GGT.Examples.SparseOrders
public import GGT.Examples.LampDelay
public import GGT.Growth.LampWordProblem
public import GGT.Presentation.StablePowers

/-!
# No computable window bound despite a word problem algorithm

**Sources.** Arzhantseva, Lafont and Minasyan,
[proof of Proposition 3.2](https://people.math.osu.edu/lafont.1/jgt-2013-0050.pdf#page=8),
impose torsion while retaining a word problem algorithm. We use the diagonal
products of [Brieussel and Zheng, §2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
instead of Hall's group and pass to integer lamps. The window obstruction
concerns this one generating family. We make no finite presentation claim.
-/

@[expose] public section

namespace DelayedCursor

open SparseOrders RestrictedWreath.LampOrbit

/-- A single four-generator group, chosen before the proposed cutoff. -/
noncomputable def lamps :=
  RestrictedWreath.generators Int.unitStep (generators orders)

abbrev LampWord := List ((Unit ⊕ Fin 3) × Bool)

def wordTest : LampWord → Bool := RestrictedWreath.wordTest (test approx)

theorem wordTest_iff (w : LampWord) :
    wordTest w = true ↔ lamps.wordProd w = 1 :=
  RestrictedWreath.wordTest_iff (generators orders) _ (fun u ↦ test_iff orders u _ approx_spec) w

variable (F : ℕ → ℕ) (hF : Computable F)

include hF

private theorem witness (r : ℕ) :
    ∃ (n : ℕ) (g : group orders), Nat.Prime (orderOf g) ∧ r < orderOf g ∧
      (generators orders).wordLength g ≤ 4 * n + 4 ∧ ∀ j ≤ 4 * n + 5, F j < orderOf g := by
  obtain ⟨n, hp, hr, hf⟩ := sparse F hF r
  refine ⟨n, pulse orders n, ?_⟩
  rw [orderOf_pulse]
  exact ⟨hp, hr, pulse_length _ _, hf⟩

/-- The first failure is exactly one letter after a prime number of periods,
where that prime exceeds the proposed computable bound. -/
theorem exact_delay (r : ℕ) :
    ∃ (w : LampWord) (p : ℕ), r < w.length ∧ Nat.Prime p ∧ F w.length < p ∧
      lamps.stableWordLength (lamps.wordProd w) = 1 ∧
      ∀ k, lamps.HasLocalPowers k w ↔ k ≤ p * w.length :=
  exists_delayed_sparse_prime_period (generators orders) F (witness F hF) r

/-- Even testing the proposed number of whole copies, at every cyclic starting
point, can miss a later failure. The examples have arbitrarily large length. -/
theorem no_window_bound (r : ℕ) :
    ∃ w : LampWord, r < w.length ∧ lamps.stableWordLength (lamps.wordProd w) = 1 ∧
      lamps.HasLocalPowers (F w.length * w.length) w ∧
      ¬ ∀ m, lamps.IsGeodesic (List.replicate m w).flatten := by
  obtain ⟨w, p, hr, _, hf, hs, ht⟩ := exact_delay F hF r
  refine ⟨w, hr, hs, (ht _).mpr (Nat.mul_le_mul_right _ hf.le), fun h ↦ ?_⟩
  have hall := (lamps.stableWordLength_eq_length_iff_all_windows w).mp
    ((lamps.stableWordLength_eq_length_iff w).mpr h)
  have := (ht _).mp (hall (p * w.length + 1))
  omega

theorem no_positive_fraction {ε : ℝ} (hε : 0 < ε) :
    ∃ w : LampWord, 0 < w.length ∧ lamps.HasLocalPowers (F w.length) w ∧
      lamps.stableWordLength (lamps.wordProd w) / w.length < ε :=
  exists_delayed_sparse_small_ratio (generators orders) F (witness F hF) hε

end DelayedCursor
