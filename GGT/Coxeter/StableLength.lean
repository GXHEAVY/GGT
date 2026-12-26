/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Walls
public import GGT.Growth.StableWordLength
public import GGT.Metric.WallSpeed
import Mathlib.Data.Set.Finite.List

/-!
# Lengths of powers in arbitrary Coxeter systems

**Sources.** [Dyer (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion cocycle. Compare Cornulier's
[Corollaries 6.A.2 and 6.A.4, pp. 42–43](https://www.normalesup.org/~cornulier/fw.pdf#page=42)
on cardinal definite functions and undistorted cyclic subgroups. We work
directly with the inversion cocycle and lengths for simple reflections.
Neither the rank nor the group need be finite.
-/

@[expose] public section

open Set

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem isWallCocycle_leftInversions (w : W) :
    Equiv.Perm.IsWallCocycle (MulAut.conj w).toEquiv (cs.leftInversions w)
      (fun n : ℕ ↦ cs.leftInversions (w ^ n)) where
  finite := cs.finite_leftInversions w
  zero := by simp
  step n := by rw [pow_succ', cs.leftInversions_mul]; rfl

/-- The length of powers has integral slope and bounded nonnegative error.
The error is eventually a constant plus a periodic term. -/
theorem length_pow_growth (w : W) :
    ∃ k C : ℕ, cs.generators.stableWordLength w = k ∧
      (∀ n : ℕ, n * k ≤ cs.length (w ^ n) ∧ cs.length (w ^ n) ≤ n * k + C) ∧
      ∃ N b p : ℕ, 0 < p ∧ ∃ r : ℕ → ℕ, Function.Periodic r p ∧ r 0 = 0 ∧
        ∀ n ≥ N, cs.length (w ^ n) = n * k + b + r n := by
  have h := (cs.isWallCocycle_leftInversions w).ncard_growth
  simp only [cs.ncard_leftInversions] at h
  obtain ⟨k, C, bounds, eventual⟩ := h
  refine ⟨k, C, le_antisymm ?_ ?_, bounds, eventual⟩
  · apply cs.generators.stableWordLength_le w (B := C)
    intro n
    rw [cs.generators_wordLength, mul_comm]
    exact_mod_cast (bounds n).2
  · apply cs.generators.le_stableWordLength
    intro n
    rw [cs.generators_wordLength, mul_comm]
    exact_mod_cast (bounds n).1

theorem stableWordLength_integral (w : W) :
    ∃ k : ℕ, cs.generators.stableWordLength w = k := by
  obtain ⟨k, _, he, _⟩ := cs.length_pow_growth w
  exact ⟨k, he⟩

/-- Every word contains a reduced subword representing the same element. -/
theorem exists_isReduced_sublist (l : List B) :
    ∃ m : List B, m.Sublist l ∧ cs.IsReduced m ∧ cs.wordProd l = cs.wordProd m := by
  induction l with
  | nil => exact ⟨[], .slnil, by simp [IsReduced], rfl⟩
  | cons i l ih =>
    obtain ⟨m, hml, hr, he⟩ := ih
    rw [cs.wordProd_cons, he]
    rcases cs.length_simple_mul (cs.wordProd m) i with h | h
    · refine ⟨i :: m, hml.cons_cons i, ?_, (cs.wordProd_cons i m).symm⟩
      rw [IsReduced, cs.wordProd_cons, h, hr.eq, List.length_cons]
    · obtain ⟨j, hj, he⟩ := cs.eraseIdx_of_isLeftInversion
        (show cs.IsLeftInversion (cs.wordProd m) (cs.simple i) from
          ⟨cs.isReflection_simple i, by omega⟩)
      refine ⟨m.eraseIdx j, (List.eraseIdx_sublist _ _).trans (hml.cons i), ?_, he⟩
      rw [IsReduced, ← he, List.length_eraseIdx_of_lt hj]
      rw [hr.eq] at h
      omega

theorem wordProd_repeatedWord (l : List B) (n : ℕ) :
    cs.wordProd (List.replicate n l).flatten = cs.wordProd l ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, cs.wordProd_append, ih, pow_succ']

/-- Bounded lengths of powers force finite order even with infinitely many
generators. The reduced expressions can be chosen on one finite alphabet. -/
theorem isOfFinOrder_of_length_pow_le {w : W} {C : ℕ} (h : ∀ n : ℕ, cs.length (w ^ n) ≤ C) :
    IsOfFinOrder w := by
  obtain ⟨l, _, rfl⟩ := cs.exists_isReduced w
  let D := {i : B // i ∈ l}
  let : Finite D := l.finite_toSet.to_subtype
  apply finite_powers.mp
  apply ((List.finite_length_le D C).image (fun k ↦ cs.wordProd k.unattach)).subset
  intro x hx
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
  clear hx
  obtain ⟨m, hm, hr, he⟩ := cs.exists_isReduced_sublist (List.replicate n l).flatten
  rw [cs.wordProd_repeatedWord] at he
  have sub (i : B) (hi : i ∈ m) : i ∈ l := by
    obtain ⟨u, hu, hi⟩ := List.mem_flatten.mp (hm.subset hi)
    rwa [(List.mem_replicate.mp hu).2] at hi
  refine ⟨m.attachWith _ sub, ?_, ?_⟩
  · change (m.attachWith _ sub).length ≤ C
    rw [List.length_attachWith, ← hr.eq, ← he]
    exact h n
  · simpa only [List.unattach_attachWith] using he.symm

theorem stableWordLength_eq_zero_iff_isOfFinOrder (w : W) :
    cs.generators.stableWordLength w = 0 ↔ IsOfFinOrder w := by
  constructor
  · intro he
    obtain ⟨k, C, hk, hb, _⟩ := cs.length_pow_growth w
    have hz : k = 0 := Nat.cast_eq_zero.mp (hk.symm.trans he)
    apply cs.isOfFinOrder_of_length_pow_le (C := C)
    intro n
    simpa [hz] using (hb n).2
  · intro hw
    let := cs.generators.normedGroup
    exact MulAction.stableLength_eq_zero_of_isOfFinOrder w (1 : W) hw

/-- Every infinite-order element has speed at least one in the simple generators. -/
theorem one_le_stableWordLength {w : W} (hw : ¬IsOfFinOrder w) :
    1 ≤ cs.generators.stableWordLength w := by
  obtain ⟨k, hk⟩ := cs.stableWordLength_integral w
  have h : k ≠ 0 := fun he ↦ hw ((cs.stableWordLength_eq_zero_iff_isOfFinOrder w).mp
    (by rw [hk, he, Nat.cast_zero]))
  rw [hk]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem le_length_pow_of_infinite_order {w : W} (hw : ¬IsOfFinOrder w) (n : ℕ) :
    n ≤ cs.length (w ^ n) := by
  have h := cs.generators.stableWordLength_le_length (w ^ n)
  rw [cs.generators.stableWordLength_pow, cs.generators_wordLength] at h
  have h' : (n : ℝ) ≤ cs.length (w ^ n) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (cs.one_le_stableWordLength hw)).trans h
  exact_mod_cast h'

end CoxeterSystem
