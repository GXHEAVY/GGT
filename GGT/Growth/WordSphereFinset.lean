/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordSphere

/-!
# Computing word spheres

**Source.** Baake and Grimm,
[Coordination sequences, §1](https://arxiv.org/pdf/cond-mat/9706122#page=1)
count vertices at a fixed distance. For a group with enumerated generators
we take differences of the previously verified Schreier balls.
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq G] (P : Generators G ι)

/-- Enumerate each element at length n exactly once. -/
def wordSphereFinset : ℕ → Finset G
  | 0 => {1}
  | n + 1 => P.schreierBallFinset 1 (n + 1) \ P.schreierBallFinset 1 n

@[simp]
theorem mem_wordSphereFinset {g : G} {n : ℕ} :
    g ∈ P.wordSphereFinset n ↔ P.wordLength g = n := by
  cases n with
  | zero => simp [wordSphereFinset, wordLength_eq_zero_iff]
  | succ n =>
    simp only [wordSphereFinset, Finset.mem_sdiff, mem_schreierBallFinset,
      mem_schreierBall_mul_iff, inv_one, mul_one]
    omega

theorem card_wordSphereFinset (n : ℕ) :
    (P.wordSphereFinset n).card = (P.wordSphere n).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  exact P.mem_wordSphereFinset

end Group.Generators
