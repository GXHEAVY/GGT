/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Vendor.Grigorchuk.Basic

/-!
# The Grigorchuk groups `G_ω`

**Source.** R. I. Grigorchuk, *Degrees of growth of finitely generated groups, and the
theory of invariant means* (1984,
[English translation, 1985](https://doi.org/10.1070/IM1985v025n02ABEH001281)), introduced
the family. We index each generator by the symbol giving its trivial left section.

A sequence `ω : ℕ → Fin 3` determines three automorphisms
`b_ω, c_ω, d_ω` (indexed `0, 1, 2`). Generator `k` acts on the rightmost branch as follows. At a
vertex `1ʲ0`, it acts on the subtree below trivially if `ω j = k`, and by `a` otherwise. The
generator `a` swaps the root's children as before.

Taking the right section of `b_ω` gives `b_{σω}`, where `σ` shifts the sequence.
We therefore define the generators at every offset `j` as `genAt ω k j`.

## Main statements

* `genAt_eq_phi`: `genAt ω k j = phi (1 or a) (genAt ω k (j + 1))`.
* `genAt_mul_self`, `genAt_mul_genAt` give the Klein four relations at every offset.
  Different indices can name the same automorphism. For example, for the constant zero
  sequence, `b_ω = 1` and `c_ω = d_ω`.
* `a_mul_genAt_pow_four`: `(a * genAt ω k 0) ^ 4 = 1` whenever `ω 0 = k`.
* `genAt_first`, `Gω_first`: with `ω n = 2 - n (mod 3)` this is exactly the first Grigorchuk
  group of `Basic.lean`.
-/

@[expose] public section

open InfiniteBinaryTree InfiniteBinaryTree.TreeAut

namespace Grigorchuk

/-- The action of generator `k` of `G_ω`, read from level `j` of `ω`. -/
def genFun (ω : ℕ → Fin 3) (k : Fin 3) : ℕ → InfiniteBinaryTree → InfiniteBinaryTree
  | _, [] => []
  | j, i :: w =>
    i :: if i = 0 then (if ω j = k then w else (swapRoot : TreeAut) w) else genFun ω k (j + 1) w

variable (ω : ℕ → Fin 3)

lemma genFun_zero_cons (k : Fin 3) (j : ℕ) (w : InfiniteBinaryTree) :
    genFun ω k j (0 :: w) = 0 :: if ω j = k then w else (swapRoot : TreeAut) w := by
  simp [genFun]

lemma genFun_one_cons (k : Fin 3) (j : ℕ) (w : InfiniteBinaryTree) :
    genFun ω k j (1 :: w) = 1 :: genFun ω k (j + 1) w := by
  simp [genFun]

lemma genFun_involutive (k : Fin 3) (j : ℕ) (v : InfiniteBinaryTree) :
    genFun ω k j (genFun ω k j v) = v := by
  induction v generalizing j with
  | nil => rfl
  | cons i w ih =>
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [genFun_zero_cons]
      split_ifs <;> simp [swapRoot_apply_apply]
    · simp [genFun_one_cons, ih]

lemma genFun_isPrefix (k : Fin 3) (j : ℕ) (v w : InfiniteBinaryTree) :
    v <+: w ↔ genFun ω k j v <+: genFun ω k j w := by
  induction v generalizing j w with
  | nil => simp [genFun]
  | cons i v ih =>
    cases w with
    | nil => simp [genFun]
    | cons i' w =>
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one i' with rfl | rfl
      · simp only [genFun_zero_cons, List.cons_prefix_cons, true_and]
        split_ifs <;> simp
      · simp [genFun_zero_cons, genFun_one_cons, List.cons_prefix_cons]
      · simp [genFun_zero_cons, genFun_one_cons, List.cons_prefix_cons]
      · simp only [genFun_one_cons, List.cons_prefix_cons, true_and]
        exact ih (j + 1) w

/-- Generator `k` of `G_ω`, read from level `j` of `ω`. -/
def genAt (k : Fin 3) (j : ℕ) : TreeAut where
  toEquiv :=
    { toFun := genFun ω k j
      invFun := genFun ω k j
      left_inv := genFun_involutive ω k j
      right_inv := genFun_involutive ω k j }
  map_rel_iff' {_ _} := (genFun_isPrefix ω k j _ _).symm

@[simp] lemma genAt_apply (k : Fin 3) (j : ℕ) (v : InfiniteBinaryTree) :
    genAt ω k j v = genFun ω k j v := rfl

/-- The wreath recursion: the left section is `1` or `a`, the right one moves one level along
`ω`. -/
lemma genAt_eq_phi (k : Fin 3) (j : ℕ) :
    genAt ω k j = phi (if ω j = k then 1 else swapRoot) (genAt ω k (j + 1)) :=
  TreeAut.ext fun v ↦ by
    cases v with
    | nil => rfl
    | cons i w =>
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [genAt_apply, genFun_zero_cons, phi_cons]
        split_ifs <;> simp
      · simp [genFun_one_cons, phi_cons]

@[simp] lemma genAt_mul_self (k : Fin 3) (j : ℕ) : genAt ω k j * genAt ω k j = 1 :=
  TreeAut.ext fun v ↦ by simp [genFun_involutive]

/-- For distinct indices `k` and `k'`, the composite acts like the remaining index `-(k + k')`. -/
lemma genFun_genFun {k k' : Fin 3} (hk : k ≠ k') (j : ℕ) (v : InfiniteBinaryTree) :
    genFun ω k j (genFun ω k' j v) = genFun ω (-(k + k')) j v := by
  induction v generalizing j with
  | nil => rfl
  | cons i w ih =>
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · simp only [genFun_zero_cons]
      generalize ω j = m
      fin_cases k <;> fin_cases k' <;> fin_cases m <;>
        simp_all +decide [swapRoot_apply_apply]
    · simp [genFun_one_cons, ih]

lemma genAt_mul_genAt {k k' : Fin 3} (hk : k ≠ k') (j : ℕ) :
    genAt ω k j * genAt ω k' j = genAt ω (-(k + k')) j :=
  TreeAut.ext fun v ↦ by simp [genFun_genFun ω hk]

/-- If `ω 0 = k`, the left section of `genAt ω k 0` is trivial and `(a * genAt ω k 0) ^ 4 = 1`.
This generalises `(ad)⁴ = 1`. -/
lemma a_mul_genAt_pow_four {k : Fin 3} (hk : ω 0 = k) : (a * genAt ω k 0) ^ 4 = 1 := by
  have h2 : (a * genAt ω k 0) ^ 2 = phi (genAt ω k 1) (genAt ω k 1) := by
    rw [pow_two, genAt_eq_phi]
    simp only [hk, ↓reduceIte]
    rw [← mul_assoc, a_mul_phi_mul_a, ← phi_mul, one_mul, mul_one]
  rw [show 4 = 2 * 2 from rfl, pow_mul, h2, pow_two, ← phi_mul, genAt_mul_self, phi_one]

/-- The Grigorchuk group `G_ω`. -/
def Gω : Subgroup TreeAut := .closure {a, genAt ω 0 0, genAt ω 1 0, genAt ω 2 0}

/-! ## The first Grigorchuk group is `G_ω` for `ω = (2, 1, 0, 2, 1, 0, …)` -/

/-- A level `n`, reduced mod 3. -/
def lvl (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

@[simp] lemma lvl_zero : lvl 0 = 0 := rfl

lemma lvl_succ (n : ℕ) : lvl (n + 1) = lvl n + 1 :=
  Fin.ext (by simp only [lvl, Fin.val_add]; omega)

/-- The sequence giving the first Grigorchuk group: `ω n = 2 - n (mod 3)`. -/
def ωFirst (n : ℕ) : Fin 3 := 2 - lvl n

lemma bcdFun_one_cons' (m : Fin 3) (w : InfiniteBinaryTree) :
    bcdFun m (1 :: w) = 1 :: bcdFun (m + 1) w := by
  rcases fin3_eq_zero_or_one_or_two m with rfl | rfl | rfl <;> simp [bcdFun]

lemma bcdFun_zero_cons' (m : Fin 3) (w : InfiniteBinaryTree) :
    bcdFun m (0 :: w) = 0 :: if m = 2 then w else (swapRoot : TreeAut) w := by
  rcases fin3_eq_zero_or_one_or_two m with rfl | rfl | rfl <;> simp [bcdFun]

lemma genFun_first (k : Fin 3) (j : ℕ) (v : InfiniteBinaryTree) :
    genFun ωFirst k j v = bcdFun (k + lvl j) v := by
  induction v generalizing j with
  | nil => rfl
  | cons i w ih =>
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [genFun_zero_cons, bcdFun_zero_cons']
      have : (ωFirst j = k) ↔ (k + lvl j = 2) := eq_comm.trans eq_sub_iff_add_eq
      by_cases h : ωFirst j = k
      · simp [h, this.mp h]
      · simp [h, mt this.mpr h]
    · rw [genFun_one_cons, bcdFun_one_cons', ih, lvl_succ, add_assoc]

/-- With `ω = ωFirst`, generator `k` at level `0` is the generator `b, c, d` of the first
Grigorchuk group with the same index. -/
lemma genAt_first (k : Fin 3) : genAt ωFirst k 0 = bcd k :=
  TreeAut.ext fun v ↦ by simp [genFun_first, bcd]

theorem Gω_first : Gω ωFirst = G := by
  rw [Gω, genAt_first, genAt_first, genAt_first]
  rfl

end Grigorchuk
