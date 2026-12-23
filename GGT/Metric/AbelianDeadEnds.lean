/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.UniformEscape
public import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.WellQuasiOrder

/-!
# Finitely many dead ends in abelian groups

**Source.** Jörg Lehnert, [*Some remarks on depth of dead ends in groups*,
Theorem 1 and Lemma 4](https://arxiv.org/pdf/math/0703636#page=4).
Use Dickson's lemma on the multiplicities of signed letters in shortest words.
-/

public section

namespace Group.Generators

variable {G ι : Type*}

section Group

variable [Group G] {P : Generators G ι} {x y : G}

/-- A geodesic cannot continue past a dead end. -/
theorem IsDeadEnd.eq_one_of_add (hx : P.IsDeadEnd x)
    (he : P.wordLength (x * y) = P.wordLength x + P.wordLength y) : y = 1 := by
  by_contra hn
  have hp : P.wordLength y ≠ 0 := mt P.wordLength_eq_zero_iff.mp hn
  obtain ⟨a, b, ha, hb, rfl⟩ := P.split_wordLength
    (show P.wordLength y = 1 + (P.wordLength y - 1) by omega)
  have hd := hx a ha.le
  rw [← mul_assoc] at he
  have := P.wordLength_mul_le (x * a) b
  omega

/-- If every dead end is within radius r, a common target at radius r+1
suffices for the dead ends. Everywhere else one step works. -/
theorem uniformEscape_of_deadEnd_bound [Finite ι] [Infinite G] {r : ℕ}
    (h : ∀ x, P.IsDeadEnd x → P.wordLength x ≤ r) : P.HasUniformEscape (2 * r + 1) := by
  obtain ⟨y, hy⟩ := P.exists_wordLength_eq (r + 1)
  intro x
  by_cases hx : P.IsDeadEnd x
  · have hr := h x hx
    refine ⟨x⁻¹ * y, (P.wordLength_mul_le _ _).trans ?_, ?_⟩
    · rw [wordLength_inv, hy]
      omega
    · rw [mul_inv_cancel_left, hy]
      exact Nat.lt_succ_of_le hr
  unfold IsDeadEnd at hx
  push Not at hx
  obtain ⟨g, hg, he⟩ := hx
  exact ⟨g, by omega, he⟩

end Group

variable [CommGroup G] {P : Generators G ι} {u v : List (ι × Bool)}

theorem wordProd_perm (P : Generators G ι) (h : u.Perm v) :
    P.wordProd u = P.wordProd v := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨i, b⟩ := a
    rw [wordProd_cons, wordProd_cons, ih]
  | swap a b _ =>
    obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    simp only [wordProd_cons]
    exact mul_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- No shortest word can contain all the letters of a dead end, with
multiplicity, unless it represents that same element. -/
theorem IsDeadEnd.wordProd_eq_of_subperm (hx : P.IsDeadEnd (P.wordProd u))
    (hv : P.IsGeodesic v) (h : u.Subperm v) : P.wordProd u = P.wordProd v := by
  obtain ⟨w, hw, hs⟩ := List.subperm_iff.mp h
  obtain ⟨t, ht⟩ := hs.exists_perm_append
  have hp : v.Perm (u ++ t) := hw.symm.trans ht
  have he := P.wordProd_perm hp
  rw [wordProd_append] at he
  have hl := hv.eq
  rw [he, hp.length_eq, List.length_append] at hl
  have hu := P.wordLength_wordProd_le u
  have ht' := P.wordLength_wordProd_le t
  have := P.wordLength_mul_le (P.wordProd u) (P.wordProd t)
  rw [he, hx.eq_one_of_add (y := P.wordProd t) (by omega), mul_one]

variable (P) [Finite ι]

theorem finite_deadEnds : {x | P.IsDeadEnd x}.Finite := by
  classical
  by_contra! hi
  let f := hi.natEmbedding _
  choose w hw he using fun i ↦ P.exists_isGeodesic (f i).val
  obtain ⟨i, j, hij, h⟩ := wellQuasiOrdered_le
    (fun i (a : ι × Bool) ↦ (w i).count a)
  have hx : P.IsDeadEnd (P.wordProd (w i)) := he i ▸ (f i).property
  apply hij.ne
  apply f.injective
  apply Subtype.ext
  rw [← he, ← he]
  exact hx.wordProd_eq_of_subperm (hw j) (List.subperm_iff_count.mpr h)

theorem uniformEscape_of_commGroup [Infinite G] : ∃ R, P.HasUniformEscape R := by
  obtain ⟨r, hr⟩ := (P.finite_deadEnds.image P.wordLength).bddAbove
  exact ⟨_, uniformEscape_of_deadEnd_bound (r := r) fun x hx ↦ hr ⟨x, hx, rfl⟩⟩

end Group.Generators
