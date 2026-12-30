/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Coxeter.MedianLimits

/-!
# Prefixes, an extra generator and a braid

**Source.** [Gaetz and Gao, Proposition 5.1](https://escholarship.org/content/qt0hz0g20z/qt0hz0g20z.pdf#page=12).
-/

open Set SimpleGraph

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

example (hr : M.IsRightAngled) (x y : W) :
    ∃ m, ∀ v, cs.length v + cs.length (v⁻¹ * m) = cs.length m ↔
      cs.WeakPrefix v x ∧ cs.WeakPrefix v y := by
  obtain ⟨m, ⟨_, hm⟩, _⟩ := cs.existsUnique_weakMeet hr x y
  exact ⟨m, fun v ↦ (cs.weakPrefix_iff _ _).symm.trans (hm v)⟩

example (hr : M.IsRightAngled) {i j : B} (h : cs.simple i ≠ cs.simple j) :
    (mulCayley (range cs.simple)).IsMedianGraph ∧
    ¬ (mulCayley (insert (cs.simple i * cs.simple j) (range cs.simple))).IsMedianGraph := by
  have hn (k : B) : cs.simple k ≠ 1 := by
    intro he
    have hl := cs.length_simple k
    simp [he] at hl
  refine ⟨cs.isMedianGraph_of_rightAngled hr, not_median_insert_mul
    (mem_range_self i) (mem_range_self j) (hn i) (hn j) ?_⟩
  intro he
  apply h
  simpa using congrArg (· * cs.simple j) he

variable (a : CoxeterSystem (CoxeterMatrix.A 2) W)

example : ¬ (mulCayley (range a.simple)).IsMedianGraph := a.not_median_A₂

example (v : W) :
    a.WeakPrefix v (a.wordProd [0, 1]) ∧ a.WeakPrefix v (a.wordProd [1, 0]) ↔
      a.WeakPrefix v 1 := a.weakMeet_braid v
