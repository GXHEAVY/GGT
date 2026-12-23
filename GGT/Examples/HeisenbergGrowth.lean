/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.HeisenbergCentre
public import GGT.Growth.LatticeMetric
import Mathlib.Tactic.Linarith

/-!
# Quartic growth and central distortion

**Source.** Clara Löh, *Geometric Group Theory*,
[§5.1, p. 127](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135).
We first count with two generators. Comparison then includes the generating
set with the central element added and all other finite generating families.
-/

@[expose] public section

namespace IntegralHeisenberg

open Multiplicative Set

private theorem word_bounds (w : List (Bool × Bool)) :
    (generators.wordProd w).x.natAbs ≤ w.length ∧
    (generators.wordProd w).y.natAbs ≤ w.length ∧
    (generators.wordProd w).z.natAbs ≤ w.length ^ 2 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hz : (w.length + 1) ^ 2 = w.length ^ 2 + 2 * w.length + 1 := by ring
    rcases p with ⟨i, s⟩
    rw [Group.Generators.wordProd_cons, List.length_cons, hz]
    cases i <;> cases s <;>
      simp [generators, a, b, horizontal, vertical] at * <;> omega

/-- A ball is bounded by a coordinate box with two linear sides and a
quadratic side. -/
theorem coordinates_le {g : IntegralHeisenberg} {r : ℕ} (h : generators.wordLength g ≤ r) :
    g.x.natAbs ≤ r ∧ g.y.natAbs ≤ r ∧ g.z.natAbs ≤ r ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := (generators.wordLength_le_iff _).mp h
  obtain ⟨hx, hy, hz⟩ := word_bounds w
  exact ⟨hx.trans hw, hy.trans hw, hz.trans (Nat.pow_le_pow_left hw _)⟩

/-- Every point of the same box is reached within six times the radius. -/
theorem length_le_of_coordinates {g : IntegralHeisenberg} {r : ℕ}
    (hx : g.x.natAbs ≤ r) (hy : g.y.natAbs ≤ r) (hz : g.z.natAbs ≤ r ^ 2) :
    generators.wordLength g ≤ 6 * r := by
  have ha (i : ℤ) : generators.wordLength (a ^ i) ≤ i.natAbs := by
    cases i with
    | ofNat n => simpa using length_a n
    | negSucc n => simpa [zpow_negSucc, Group.Generators.wordLength_inv] using length_a (n + 1)
  have hb (i : ℤ) : generators.wordLength (b ^ i) ≤ i.natAbs := by
    cases i with
    | ofNat n => simpa using length_b n
    | negSucc n => simpa [zpow_negSucc, Group.Generators.wordLength_inv] using length_b (n + 1)
  have hc : generators.wordLength (c ^ g.z) ≤ 4 * r := by
    rw [central_length_iff, show 4 * r / 4 = r by omega, show (4 * r + 2) / 4 = r by omega]
    simpa [pow_two] using hz
  rw [← normal_form g]
  exact (generators.wordLength_mul_le _ _).trans ((Nat.add_le_add
    ((generators.wordLength_mul_le _ _).trans (Nat.add_le_add (hb g.y) (ha g.x))) hc).trans
      (by omega))

def box (r : ℕ) : Set IntegralHeisenberg :=
  {g | g.x.natAbs ≤ r ∧ g.y.natAbs ≤ r ∧ g.z.natAbs ≤ r ^ 2}

private def boxEquiv (r : ℕ) : box r ≃
    Icc (-(r : ℤ)) r × Icc (-(r : ℤ)) r × Icc (-(r ^ 2 : ℕ) : ℤ) (r ^ 2 : ℕ) where
  toFun g := by
    obtain ⟨g, hx, hy, hz⟩ := g
    exact (⟨g.x, by rw [mem_Icc]; omega⟩, ⟨g.y, by rw [mem_Icc]; omega⟩,
      ⟨g.z, by rw [mem_Icc]; omega⟩)
  invFun p := by
    rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    rw [mem_Icc] at hx hy hz
    exact ⟨⟨x, y, z⟩, by change x.natAbs ≤ _ ∧ y.natAbs ≤ _ ∧ z.natAbs ≤ _; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem box_card (r : ℕ) : (box r).ncard = (2 * r + 1) ^ 2 * (2 * r ^ 2 + 1) := by
  have hi (n : ℕ) : Nat.card (Icc (-(n : ℤ)) n) = 2 * n + 1 := by
    rw [Nat.card_coe_set_eq, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
    omega
  rw [← Nat.card_coe_set_eq, Nat.card_congr (boxEquiv r), Nat.card_prod, Nat.card_prod,
    hi, hi, pow_two (2 * r + 1), Nat.mul_assoc]

theorem wordGrowth_le_box (r : ℕ) : generators.wordGrowth r ≤ (box r).ncard := by
  have hf : Finite (box r) := Finite.of_equiv _ (boxEquiv r).symm
  exact ncard_le_ncard (fun _ h ↦ coordinates_le h) (Set.finite_coe_iff.mp hf)

theorem box_le_wordGrowth (r : ℕ) : (box r).ncard ≤ generators.wordGrowth (6 * r) :=
  ncard_le_ncard (fun _ h ↦ length_le_of_coordinates h.1 h.2.1 h.2.2)
    (generators.finite_wordBall _)

private theorem box_growth : HasPolynomialGrowthOfDegree (fun r ↦ (box r).ncard) 4 := by
  refine ⟨1, 27, by decide, by decide, fun r hr ↦ ?_⟩
  simp only [box_card, one_mul]
  have h₁ : r ≤ 2 * r + 1 := by omega
  have h₂ : r ^ 2 ≤ 2 * r ^ 2 + 1 := by omega
  have h₃ : 2 * r + 1 ≤ 3 * r := by omega
  have h₄ : 2 * r ^ 2 + 1 ≤ 3 * r ^ 2 := by have := pow_pos hr 2; omega
  constructor
  · convert Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2) h₂ using 1
    ring
  · apply (Nat.mul_le_mul (Nat.pow_le_pow_left h₃ 2) h₄).trans
    exact le_of_eq (by ring)

theorem generators_growth : HasPolynomialGrowthOfDegree generators.wordGrowth 4 :=
  box_growth.of_comparison generators.wordGrowth_mono generators.wordGrowth_pos
    (A := 1) (B := 6) (C := 1) (D := 1) (by decide) (by decide) (by decide) (by decide)
    (fun r ↦ by simpa using box_le_wordGrowth r) (fun r ↦ by simpa using wordGrowth_le_box r)

variable {ι κ : Type*} [Finite ι] [Finite κ] (P : Group.Generators IntegralHeisenberg ι)

theorem polynomialGrowth : HasPolynomialGrowthOfDegree P.wordGrowth 4 :=
  (generators.polynomialGrowth_iff_of_quasiIsometry P
    (generators.isQuasiIsometry_id P) 4).mp generators_growth

theorem no_embedding_in_three_space (Q : Group.Generators (IntLattice.Lattice 3) κ)
    (f : IntegralHeisenberg → IntLattice.Lattice 3) : ¬P.IsQuasiIsometricEmbedding Q f := by
  intro h
  have : 4 ≤ 3 := (P.growthLE_of_quasiIsometricEmbedding Q h).degree_le
    Q.wordGrowth_mono Q.wordGrowth_pos (polynomialGrowth P) (IntLattice.polynomialGrowth Q)
  omega

/-- Quadratic distortion prevents the central inclusion from being a
quasi-isometric embedding with any finite generating families. -/
theorem central_distorted (Q : Group.Generators (Multiplicative ℤ) κ) :
    ¬Q.IsQuasiIsometricEmbedding P central := by
  intro h
  have hu : Int.unitStep.IsQuasiIsometricEmbedding generators central :=
    (P.isQuasiIsometry_id generators).embedding.comp
      (h.comp (Int.unitStep.isQuasiIsometry_id Q).embedding)
  obtain ⟨C, _, hc⟩ := hu.wordLength_bounds
  let r := 4 * C + 1
  let k := r * r
  let v := ofAdd (k : ℤ)
  have hl : k ≤ Int.unitStep.wordLength v := by
    have hv : (k : ℤ) ∈ Int.unitStep.schreierBall (0 : ℤ) (Int.unitStep.wordLength v) :=
      Int.unitStep.mem_schreierBall_iff.mpr ⟨v, le_rfl, show (k : ℤ) + 0 = k from add_zero _⟩
    rw [Int.unitStep_schreierBall, mem_Icc] at hv
    omega
  have he : generators.wordLength (central v) ≤ 2 * (r + r) := by
    rw [show central v = c ^ k by rw [← zpow_natCast, c_zpow]]
    exact central_length_of_le_mul le_rfl
  have h₁ := (hc 1 v).2
  simp only [map_one, inv_one, one_mul] at h₁
  have h₂ := hl.trans (h₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C he) _))
  unfold k r at h₂
  nlinarith

end IntegralHeisenberg
