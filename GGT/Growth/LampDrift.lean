/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampResidue
public import GGT.Growth.LampTravel
public import GGT.Growth.UnitStepLength

/-!
# Stable length of a moving cursor on the integer line

**Sources.** Mercier, [Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
computes conjugacy length from coset products and an optimal walk.
Brieussel and Gournay, [Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate travel and adjustment costs. For nonzero cursor displacement we show
that a conjugate concentrated on consecutive residues has shortest words whose
powers are all shortest. This computes stable word length.
-/

@[expose] public section

namespace RestrictedWreath

open Function Multiplicative

local notation "D" => Multiplicative ℤ
local notation "W" => RestrictedWreath D D
local notation "P" => generators Int.unitStep Int.unitStep

/-- Multiplication adds the two masses if no site receives two nonzero contributions. -/
theorem lampMass_mul_of_disjoint {Q : Type*} [Group Q] (x y : RestrictedWreath D Q)
    (h : ∀ i : Q, x.val.left i = 1 ∨ y.val.left (x.val.right⁻¹ * i) = 1) :
    lampMass (x * y) = lampMass x + lampMass y := by
  have fin (z : RestrictedWreath D Q) :
      HasFiniteSupport (fun i ↦ (z.val.left i).toAdd.natAbs) := by
    apply (show (mulSupport z.val.left).Finite from z.property).subset
    intro i hi
    exact fun he ↦ hi (by simp [he])
  rw [← lampMass_move_mul x.val.right y]
  unfold lampMass
  rw [← finsum_add_distrib (fin x) (fin _)]
  apply finsum_congr
  intro i
  rcases h i with h | h <;> simp [h]

/-- Lamp adjustments and displacement both cost letters, in any cursor group. -/
theorem lampMass_add_cursor_le_wordLength {Q κ : Type*} [Group Q]
    (B : Group.Generators Q κ) (x : RestrictedWreath D Q) :
    lampMass x + B.wordLength x.val.right ≤ (generators Int.unitStep B).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (generators Int.unitStep B).exists_isGeodesic x
  rw [lampMass_wordProd B hw, hw.eq]
  exact lampCount_add_cursor_le B w

/-- With a nonnegative endpoint and all lamps along the way, move directly to the right. -/
theorem InLampInterval.wordLength_eq {x : W} {n : ℕ} (h : InLampInterval x 0 n)
    (hx : x.val.right.toAdd = n) :
    (P).wordLength x = lampMass x + n := by
  apply le_antisymm
  · induction n generalizing x with
    | zero =>
      have he : x = 1 := by
        apply Subtype.ext
        ext i
        · by_contra hn
          obtain ⟨hl, hu⟩ := h i hn
          omega
        · apply toAdd.injective
          exact hx
      simp [he]
    | succ n ih =>
      let a := x.val.left 1
      let u := lamp D D 1 a⁻¹ * x
      let m := move D D (ofAdd 1)
      let v := m⁻¹ * u
      have hv : v.val.right.toAdd = n := by
        simp [v, m, u, hx]
      have hs : InLampInterval v 0 n := by
        intro i hi
        have h0 : ofAdd 1 * i ≠ (1 : D) := by
          intro he
          simp [v, m, u, he, a] at hi
        have he : x.val.left (ofAdd 1 * i) ≠ 1 := by
          simpa [v, m, u, h0] using hi
        obtain ⟨hl, hu⟩ := h _ he
        have hn : 1 + i.toAdd ≠ 0 := fun ht ↦ h0 (toAdd.injective ht)
        rw [toAdd_mul, toAdd_ofAdd] at hl hu
        omega
      have hm : lampMass v + a.toAdd.natAbs = lampMass x := by
        rw [show v = move D D (ofAdd 1)⁻¹ * u by simp [v, m], lampMass_move_mul]
        simpa [u, a] using lampMass_lamp_mul 1 a⁻¹ x
      have h₁ : (P).wordLength m ≤ 1 :=
        (length_move Int.unitStep Int.unitStep _).trans_eq (Int.unitStep_length _)
      have h₂ := (length_lamp Int.unitStep Int.unitStep a).trans_eq (Int.unitStep_length a)
      have h₃ := ih hs hv
      have h₄ := (P).wordLength_mul_le m v
      have h₅ := (P).wordLength_mul_le (lamp D D 1 a) (m * v)
      rw [show lamp D D 1 a * (m * v) = x by simp [v, u]] at h₅
      omega
  · simpa [Int.unitStep_length, hx] using lampMass_add_cursor_le_wordLength Int.unitStep x

/-- Successive copies occupy disjoint intervals of lamps. -/
theorem InLampInterval.pow {x : W} {d : ℕ} (h : InLampInterval x 0 d)
    (hx : x.val.right.toAdd = d) (n : ℕ) :
    InLampInterval (x ^ n) 0 (n * d : ℕ) ∧ lampMass (x ^ n) = n * lampMass x := by
  induction n with
  | zero => simp [InLampInterval]
  | succ n ih =>
    rw [pow_succ', Nat.succ_mul, Nat.succ_mul]
    constructor
    · intro i hi
      by_cases he : x.val.left i = 1
      · have hn : (x ^ n).val.left (x.val.right⁻¹ * i) ≠ 1 := by
          simpa [he] using hi
        have hh := ih.1 _ hn
        rw [toAdd_mul, toAdd_inv, hx] at hh
        omega
      · have hh := h i he
        omega
    · rw [lampMass_mul_of_disjoint x (x ^ n), ih.2, add_comm]
      intro i
      by_cases he : x.val.left i = 1
      · exact Or.inl he
      right
      by_contra hn
      have hl := (ih.1 _ hn).1
      rw [toAdd_mul, toAdd_inv, hx] at hl
      have hu := (h _ he).2
      omega

/-- A direct walk with lamps confined to one interval has shortest powers. -/
theorem InLampInterval.wordLength_pow {x : W} {d : ℕ} (h : InLampInterval x 0 d)
    (hx : x.val.right.toAdd = d) (n : ℕ) :
    (P).wordLength (x ^ n) = n * (lampMass x + d) := by
  have hp : (x ^ n).val.right.toAdd = (n * d : ℕ) := by
    rw [← position_apply, map_pow, position_apply, toAdd_pow, nsmul_eq_mul, hx, Nat.cast_mul]
  rw [(h.pow hx n).1.wordLength_eq hp, (h.pow hx n).2, mul_add]

theorem InLampInterval.stableWordLength_eq {x : W} {d : ℕ} (h : InLampInterval x 0 d)
    (hx : x.val.right.toAdd = d) :
    (P).stableWordLength x = (lampMass x + d : ℕ) := by
  apply le_antisymm
  · rw [← h.wordLength_eq hx]
    exact (P).stableWordLength_le_length x
  · apply (P).le_stableWordLength
    intro n
    rw [h.wordLength_pow hx, Nat.cast_mul, mul_comm]

private theorem exists_isConj_attains_of_interval {x : W} {d : ℤ}
    (h : InLampInterval x 0 |d|) (hx : x.val.right.toAdd = d) :
    ∃ y : W, IsConj x y ∧ (P).wordLength y = lampMass x + d.natAbs ∧
      (P).stableWordLength y = (P).wordLength y := by
  have hi : InLampInterval x 0 (d.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
  rcases le_total 0 d with hd | hd
  · have hp : x.val.right.toAdd = (d.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hd, hx]
    refine ⟨x, .refl _, hi.wordLength_eq hp, ?_⟩
    rw [hi.wordLength_eq hp, hi.stableWordLength_eq hp]
  · let m := move D D x.val.right
    let y := m * x * m⁻¹
    have hy : (y⁻¹).val.right.toAdd = (d.natAbs : ℤ) := by
      simp [y, m, hx, abs_of_nonpos hd]
    have he (i : D) : (y⁻¹).val.left i = (x.val.left i)⁻¹ := by
      simp [y, m]
    have hs : InLampInterval y⁻¹ 0 (d.natAbs : ℤ) := by
      intro i e
      rw [he] at e
      exact hi i (by simpa using e)
    have hm : lampMass y⁻¹ = lampMass x := by
      simp only [lampMass, he, toAdd_inv, Int.natAbs_neg]
    refine ⟨y, isConj_iff.mpr ⟨m, rfl⟩, ?_, ?_⟩
    · rw [← (P).wordLength_inv y, hs.wordLength_eq hy, hm]
    · have hinv : (P).stableWordLength y⁻¹ = (P).stableWordLength y := by
        let := (P).normedGroup
        exact MulAction.stableLength_inv y (1 : W)
      rw [← hinv, ← (P).wordLength_inv y, hs.wordLength_eq hy, hs.stableWordLength_eq hy]

/-- Some conjugate attains stable length, and its shortest length is the cursor
displacement plus the total absolute value of the signed sums in the residue classes. -/
theorem exists_isConj_attains (x : W) {d : ℤ} (hx : x.val.right.toAdd = d) (hd : d ≠ 0) :
    ∃ y : W, IsConj x y ∧ (P).stableWordLength x = (P).wordLength y ∧
      (P).wordLength y = d.natAbs + ∑ r ∈ Finset.Ico 0 |d|, (residueSum x d r).natAbs := by
  obtain ⟨u, hu, hp, hs, hr⟩ := exists_isConj_interval x hx hd
  obtain ⟨y, hy, hw, he⟩ := exists_isConj_attains_of_interval hs hp
  have hc := hu.trans hy
  refine ⟨y, hc, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := isConj_iff.mp hc
    rw [← hz, (P).stableWordLength_conj] at he
    rwa [← hz]
  · rw [hw, hs.lampMass_eq_sum, add_comm]
    simp only [hr]

/-- Stable word length in ℤ ≀ ℤ for any nonzero cursor displacement. -/
theorem stableWordLength_eq_residueSum (x : W) {d : ℤ} (hx : x.val.right.toAdd = d)
    (hd : d ≠ 0) :
    (P).stableWordLength x =
      ((d.natAbs + ∑ r ∈ Finset.Ico 0 |d|, (residueSum x d r).natAbs : ℕ) : ℝ) := by
  obtain ⟨_, _, he, hw⟩ := exists_isConj_attains x hx hd
  rw [he, hw]

/-- When all lamps fit in any interval of width equal to the displacement,
different lamps cannot cancel across copies. -/
theorem InLampInterval.stableWordLength_eq_of_width {x : W} {a d : ℤ}
    (h : InLampInterval x a (a + |d|)) (hx : x.val.right.toAdd = d) :
    (P).stableWordLength x = ((lampMass x + d.natAbs : ℕ) : ℝ) := by
  let m := move D D (ofAdd (-a))
  let y := m * x * m⁻¹
  have hy : y.val.right.toAdd = d := by simp [y, m, hx]
  have hs : InLampInterval y 0 |d| := by
    intro i hi
    have hu : x.val.left ((ofAdd (-a))⁻¹ * i) ≠ 1 := by simpa [y, m] using hi
    have hb := h _ hu
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hb
    omega
  have hm : lampMass y = lampMass x := by
    simpa [lampMass, y, m] using lampMass_move_mul (ofAdd (-a)) x
  obtain ⟨z, hc, hw, he⟩ := exists_isConj_attains_of_interval hs hy
  rw [hw, hm] at he
  obtain ⟨t, rfl⟩ := isConj_iff.mp hc
  rw [(P).stableWordLength_conj, show y = m * x * m⁻¹ from rfl, (P).stableWordLength_conj] at he
  exact he

end RestrictedWreath
