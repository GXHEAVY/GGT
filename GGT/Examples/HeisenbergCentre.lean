/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.PlaneRectangles
public import GGT.Growth.PowerConjugation
import Mathlib.Tactic.Ring

/-!
# Length along the centre of the integral Heisenberg group

**Sources.** Blachère, *Word distance on the discrete Heisenberg group*,
[Theorem 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/87092)
and Riley, [Proposition 2.11](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7).
We give a radius test for central powers, using the exact Dehn function of
the plane and rectangles with a partial final row.
-/

@[expose] public section

namespace IntegralHeisenberg

open Multiplicative
open scoped commutatorElement

/-- Forget the central coordinate. -/
def projection : IntegralHeisenberg →* SquareLattice.Plane where
  toFun g := (ofAdd g.x, ofAdd g.y)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_surjective : Function.Surjective projection :=
  fun p ↦ ⟨⟨p.1.toAdd, p.2.toAdd, 0⟩, rfl⟩

/-- The kernel consists of the central powers. -/
theorem ker_projection : projection.ker = central.range := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hx : g.x = 0 := congrArg (fun p ↦ p.1.toAdd) h
    have hy : g.y = 0 := congrArg (fun p ↦ p.2.toAdd) h
    exact ⟨ofAdd g.z, by ext <;> simp [central, hx, hy]⟩
  · rintro ⟨k, rfl⟩
    rfl

theorem center_eq : Subgroup.center IntegralHeisenberg = central.range := by
  rw [← ker_projection]
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  constructor
  · intro hg
    have hx := congrArg z (hg b)
    have hy := congrArg z (hg a)
    simp [a, b, horizontal, vertical] at hx hy
    change (ofAdd g.x, ofAdd g.y) = (ofAdd 0, ofAdd 0)
    congr 2
  · intro hg
    have he : g ∈ central.range := by rw [← ker_projection, MonoidHom.mem_ker]; exact hg
    obtain ⟨k, rfl⟩ := he
    exact fun h ↦ (central_commute k.toAdd h).symm.eq

private def planarWord (w : List (Bool × Bool)) : SquareLattice.Word :=
  w.map fun (i, s) ↦ (if i then Sum.inr () else Sum.inl (), s)

private theorem planar_wordProd (w : List (Bool × Bool)) :
    SquareLattice.toHeisenberg (FreeGroup.mk (planarWord w)) = generators.wordProd w := by
  induction w with
  | nil => exact map_one SquareLattice.toHeisenberg
  | cons p w ih =>
    rcases p with ⟨i, s⟩
    rw [Group.Generators.wordProd_cons, ← ih]
    have he : planarWord ((i, s) :: w) =
        [(if i then Sum.inr () else Sum.inl (), s)] ++ planarWord w := rfl
    rw [he, ← FreeGroup.mul_mk, map_mul]
    cases i <;> cases s <;>
      simp [FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, generators, SquareLattice.toHeisenberg]

theorem projection_lift :
    projection.comp SquareLattice.toHeisenberg = SquareLattice.axes.lift := by
  apply FreeGroup.ext_hom
  rintro (⟨⟩ | ⟨⟩)
  · rw [MonoidHom.comp_apply, show FreeGroup.of (Sum.inl ()) = SquareLattice.a from rfl,
      SquareLattice.toHeisenberg_a]
    rfl
  · rw [MonoidHom.comp_apply, show FreeGroup.of (Sum.inr ()) = SquareLattice.b from rfl,
      SquareLattice.toHeisenberg_b]
    rfl

/-- A central word projects to a loop of the same length. Its exponent in
absolute value cannot exceed the filling bound of the plane. -/
theorem exponent_le_dehnFunction {k : ℤ} {r : ℕ}
    (h : generators.wordLength (c ^ k) ≤ r) :
    k.natAbs ≤ SquareLattice.presentation.dehnFunction r := by
  obtain ⟨w, hw, he⟩ := (generators.wordLength_le_iff _).mp h
  have hl : (planarWord w).length ≤ r := by simpa [planarWord]
  have ht := (planar_wordProd w).trans he
  have hn : SquareLattice.axes.wordProd (planarWord w) = 1 := by
    rw [Group.Generators.wordProd, ← projection_lift, MonoidHom.comp_apply, ht, c_zpow]
    rfl
  exact SquareLattice.area_ge (SquareLattice.presentation.area_le_dehnFunction hl hn) ht

theorem length_a (i : ℕ) : generators.wordLength (a ^ i) ≤ i := by
  have ha : generators.wordLength a ≤ 1 := by
    simpa [generators] using generators.wordLength_wordProd_le [(false, true)]
  simpa using (generators.wordLength_pow_le a i).trans (Nat.mul_le_mul_left i ha)

theorem length_b (i : ℕ) : generators.wordLength (b ^ i) ≤ i := by
  have hb : generators.wordLength b ≤ 1 := by
    simpa [generators] using generators.wordLength_wordProd_le [(true, true)]
  simpa using (generators.wordLength_pow_le b i).trans (Nat.mul_le_mul_left i hb)

/-- A rectangle with q full rows of width m and one more row of width t.
The perimeter is at most 2(m + q + 1). -/
theorem partial_row (m q t : ℕ) (ht : t ≤ m) :
    generators.wordLength (c ^ (m * q + t)) ≤ 2 * (m + q + 1) := by
  have he : a ^ m * b ^ q * (a ^ (m - t))⁻¹ * b ^ (1 : ℕ) * (a ^ t)⁻¹ *
      (b ^ (q + 1))⁻¹ = c ^ (m * q + t) := by
    simp only [← zpow_natCast, a_zpow, b_zpow, c_zpow]
    ext <;> simp [horizontal, vertical, central, Nat.cast_sub ht]
  rw [← he]
  have hi (g : IntegralHeisenberg) (n : ℕ) (h : generators.wordLength g ≤ n) :
      generators.wordLength g⁻¹ ≤ n := by rwa [generators.wordLength_inv]
  have hm {g h : IntegralHeisenberg} {i j : ℕ}
      (hg : generators.wordLength g ≤ i) (hh : generators.wordLength h ≤ j) :
      generators.wordLength (g * h) ≤ i + j :=
    (generators.wordLength_mul_le _ _).trans (Nat.add_le_add hg hh)
  have h := hm (hm (hm (hm (hm (length_a m) (length_b q))
    (hi _ _ (length_a (m - t)))) (length_b 1)) (hi _ _ (length_a t))) (hi _ _ (length_b (q + 1)))
  exact h.trans (by omega)

theorem central_length_of_le_mul {k m n : ℕ} (h : k ≤ m * n) :
    generators.wordLength (c ^ k) ≤ 2 * (m + n) := by
  by_cases hz : k = 0
  · simp [hz]
  have hm : 0 < m := Nat.pos_of_ne_zero fun he ↦ hz (by simpa [he] using h)
  let q := (k - 1) / m
  let t := (k - 1) % m + 1
  have hq : q < n := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; omega)
  have ht : t ≤ m := Nat.mod_lt _ hm
  have he : m * q + t = k := by
    have hh := Nat.mod_add_div (k - 1) m
    unfold q t
    omega
  rw [← he]
  exact (partial_row m q t ht).trans (by omega)

/-- The radius-r ball cuts the centre in exactly the interval of exponents
from minus the Dehn function of the square grid to plus that value. -/
theorem central_length_iff (k : ℤ) (r : ℕ) :
    generators.wordLength (c ^ k) ≤ r ↔ k.natAbs ≤ r / 4 * ((r + 2) / 4) := by
  constructor
  · intro h
    simpa only [SquareLattice.dehnFunction_eq] using exponent_le_dehnFunction h
  · intro h
    have hl := (central_length_of_le_mul h).trans (show 2 * (r / 4 + (r + 2) / 4) ≤ r by omega)
    cases k with
    | ofNat i => simpa using hl
    | negSucc i => simpa [zpow_negSucc, Group.Generators.wordLength_inv] using hl

end IntegralHeisenberg
