/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.Torsion
public import GGT.Grigorchuk.SchreierBall
meta import GGT.Grigorchuk.WeightedLength

/-!
# Torsion and contraction with the four standard letters

**Sources.** [*What is the Grigorchuk group?*,
Theorem 7](https://math.osu.edu/sites/math.osu.edu/files/What_is_2019_Grigorchuk_Group.pdf#page=3)
and Bartholdi, [Proposition 4.2](https://arxiv.org/pdf/math/0012108#page=3).
-/

open Grigorchuk

set_option linter.hashCommand false

#guard cost [.a, .b] == 6
#guard sectionCost [.a, .b] == 5
#guard sectionCost [.b] == 5
#guard cost (reduce [.c, .d]) == 3

example : Infinite G ∧ Group.FG G ∧ IsPGroup 2 G :=
  ⟨inferInstance, letterGenerators.fg, Grigorchuk.isPGroup⟩

example (g : G) : ∃ n : ℕ, g ^ (2 ^ n : ℕ) = 1 :=
  (isPGroup_iff_pow_pow_eq_one.mp Grigorchuk.isPGroup) g

example (w : Word) (h : w.length ≤ 10) : eval w ^ (2 ^ 20 : ℕ) = 1 := by
  apply eval_pow_two_of_cost_lt w 5
  have := (cost_bounds w).2
  omega
