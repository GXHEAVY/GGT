/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallVectors
public import GGT.Coxeter.WallPrime
import GGT.Presentation.PeriodicWindow

/-!
# A straightness cutoff from a finite Coxeter matrix

**Sources.** [Marquis, p. 3](https://arxiv.org/pdf/1310.1021#page=3) defines
straight elements. Compare
[Parkinson and Yau, §7](https://arxiv.org/pdf/2107.09962#page=41)
on super-elementary roots. We use a chain of such reflections and count
their colors over a prime field. This gives a computable, coarse upper
bound for the exponent to test, depending only on the matrix.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} [Fintype B] (M : CoxeterMatrix B)

/-- One plus the number of vectors over the least suitable prime field. -/
def straightCutoff : ℕ := M.wallPrime ^ Fintype.card B + 1

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Any prime with the indicated congruences suffices. -/
theorem isStraight_iff_of_wallPrime {p : ℕ} (hp : M.IsWallPrime p) (w : W) :
    cs.IsStraight w ↔ cs.length (w ^ (p ^ Fintype.card B + 1)) =
      (p ^ Fintype.card B + 1) * cs.length w := by
  let : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨D⟩ := CoxeterMatrix.IsWallPrime.reflectionData M hp
  simpa only [ZMod.card] using D.isStraight_iff cs w

/-- A single test on the power specified by the diagram suffices to
determine whether all powers have maximal length. -/
theorem isStraight_iff_cutoff (w : W) :
    cs.IsStraight w ↔ cs.length (w ^ M.straightCutoff) = M.straightCutoff * cs.length w :=
  cs.isStraight_iff_of_wallPrime M.isWallPrime_wallPrime w

/-- The word need not be supplied as reduced. This test accepts exactly
the reduced words representing straight elements. It uses decidable
equality in the supplied group. -/
def straightWordTest [DecidableEq W] (l : List B) : Bool :=
  decide (cs.leftInvSeq (List.replicate M.straightCutoff l).flatten).Nodup

theorem straightWordTest_iff [DecidableEq W] (l : List B) :
    cs.straightWordTest l = true ↔ cs.IsReduced l ∧ cs.IsStraight (cs.wordProd l) := by
  rw [straightWordTest, decide_eq_true_eq, ← cs.isReduced_iff_nodup_leftInvSeq, IsReduced,
    cs.wordProd_repeatedWord, List.length_repeatedWord, cs.isStraight_iff_cutoff]
  constructor
  · intro he
    have hp : 0 < M.straightCutoff := Nat.succ_pos _
    have h := cs.length_pow_le (cs.wordProd l) M.straightCutoff
    rw [he] at h
    have hr := le_antisymm (cs.length_wordProd_le l) (Nat.le_of_mul_le_mul_left h hp)
    exact ⟨hr, by rw [he, hr]⟩
  · rintro ⟨hr, he⟩
    rw [he, hr.eq]


end CoxeterSystem
