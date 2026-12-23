/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.Lamplighter

/-!
# Switches, growth and torsion in the lamplighter group

**Source.** [*Amenability 2*, Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1).
-/

open Lamplighter Multiplicative RestrictedWreath

example : Nat.card (Unit ⊕ Unit) = 2 := by simp

example : 1024 ≤ Lamplighter.generators.wordGrowth 20 := Lamplighter.pow_le_wordGrowth 10

example : ∃ H : Subgroup L, Finite H ∧ Nat.card H = 1024 := finite_subgroups 10

example (x : L) (hx : IsOfFinOrder x) : orderOf x ∣ 2 :=
  orderOf_dvd_of_pow_eq_one (torsion_square hx)

example : ¬IsOfFinOrder (move Lamp Line (ofAdd 1)) := by
  rw [torsion_iff]
  simp

example (q : Line) (d : Lamp) :
    move Lamp Line q * lamp Lamp Line 1 d * (move Lamp Line q)⁻¹ = lamp Lamp Line q d := by
  rw [move_lamp, mul_one]

example : ¬MulAction.IsParadoxical L L := Lamplighter.amenable.not_isParadoxical

example : ¬Group.WordHyperbolic L := Lamplighter.not_wordHyperbolic

example : Group.OneEnded L := Lamplighter.oneEnded
