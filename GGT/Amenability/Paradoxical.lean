/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Piecewise
public import GGT.Combinatorics.Matching
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Failure of the Følner condition gives a paradoxical decomposition

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Definitions 5 and 23, Theorems 7 and 25](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
For group actions we test finite families of global translations. We use
the external boundary and reciprocal integer tolerances.
-/

@[expose] public section

namespace MulAction

open Set
open scoped Pointwise

/-- Two copies of the set can be matched to the whole set by finitely many
translations. Each point may choose its move independently. -/
def IsParadoxical (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ (f : Bool × X ≃ X) (K : Set G), K.Finite ∧ ∀ p, ∃ g ∈ K, f p = g • p.2

/-- A finite nonempty set with arbitrarily small relative external boundary
for each finite family of moves. The strict inequality forces nonemptiness. -/
def FoelnerCondition (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ K : Set G, K.Finite → ∀ n : ℕ, ∃ s : Set X, s.Finite ∧
    (n + 1) * (K • s \ s).ncard < s.ncard

variable {G X : Type*} [Group G] [MulAction G X]

theorem HasInvariantProbability.not_isParadoxical (h : HasInvariantProbability G X) :
    ¬ IsParadoxical G X := by
  rintro ⟨f, K, hk, hf⟩
  exact h.no_two_copies f.injective hk hf

/-- A finite family of moves doubling every finite subset suffices for a
paradoxical decomposition. -/
theorem isParadoxical_of_doubling {K : Set G} (hk : K.Finite) (ho : 1 ∈ K)
    (hd : ∀ s : Set X, s.Finite → 2 * s.ncard ≤ (K • s).ncard) : IsParadoxical G X := by
  let R := fun x y : X ↦ ∃ g ∈ K, y = g • x
  have hr : ∀ x, R x x := fun x ↦ ⟨1, ho, (one_smul G x).symm⟩
  have hf (x : X) : {y | R x y}.Finite := by
    apply (hk.image fun g ↦ g • x).subset
    rintro y ⟨g, hg, rfl⟩
    exact mem_image_of_mem _ hg
  suffices ∃ f : Bool × X ≃ X, ∀ p, R p.2 (f p) by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, K, hk, hf⟩
  apply Set.exists_equiv_two_copies R hr hf
  intro s
  have ht := hk.smul s.finite_toSet
  refine ⟨ht.toFinset, ?_, ?_⟩
  · simpa only [ncard_coe_finset, ncard_eq_toFinset_card _ ht] using hd _ s.finite_toSet
  · intro y hy
    obtain ⟨g, hg, x, hx, he⟩ := mem_smul.mp (ht.mem_toFinset.mp hy)
    exact ⟨x, hx, g, hg, he.symm⟩

private theorem finite_moves_pow {K : Set G} (hk : K.Finite) (n : ℕ) : (K ^ n).Finite := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hk

/-- An external boundary of relative size at least 1/k gives doubling in k
steps, after adjoining the identity move. -/
theorem double_of_expanding_smul {K : Set G} (hk : K.Finite) {k : ℕ} (hpos : 0 < k)
    (h : ∀ s : Set X, s.Finite → s.ncard ≤ k * (K • s \ s).ncard)
    (s : Set X) (hs : s.Finite) :
    2 * s.ncard ≤ ((insert 1 K) ^ k • s).ncard := by
  let L := insert (1 : G) K
  have hl : L.Finite := hk.insert _
  let T := fun n : ℕ ↦ L ^ n • s
  have hfin (n : ℕ) : (T n).Finite := (finite_moves_pow hl n).smul hs
  have hstep (n : ℕ) : T (n + 1) = T n ∪ (K • T n \ T n) := by
    rw [union_sdiff_self, show T (n + 1) = L • T n by
      simp only [T, pow_succ', mul_smul]]
    ext x
    simp [L, Set.mem_smul, or_and_right, exists_or]
  have sub (n : ℕ) : s ⊆ T n := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [hstep]
      exact ih.trans subset_union_left
  have aux (n : ℕ) : (k + n) * s.ncard ≤ k * (T n).ncard := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      have hd : Disjoint (T n) (K • T n \ T n) := Set.disjoint_left.mpr fun _ ht h' ↦ h'.2 ht
      rw [hstep, ncard_union_eq hd (hfin n) (hk.smul (hfin n)).sdiff, Nat.mul_add,
        ← Nat.add_assoc, Nat.add_mul, one_mul]
      exact Nat.add_le_add ih ((ncard_le_ncard (sub n) (hfin n)).trans (h _ (hfin n)))
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, mul_two]
  exact aux k

theorem isParadoxical_of_not_foelnerCondition (h : ¬ FoelnerCondition G X) :
    IsParadoxical G X := by
  unfold FoelnerCondition at h
  push Not at h
  obtain ⟨K, hk, n, he⟩ := h
  exact isParadoxical_of_doubling (finite_moves_pow (hk.insert 1) (n + 1))
    (Set.one_mem_pow (mem_insert _ _)) (double_of_expanding_smul hk (Nat.succ_pos n) he)

theorem HasInvariantProbability.foelnerCondition (h : HasInvariantProbability G X) :
    FoelnerCondition G X :=
  of_not_not (mt isParadoxical_of_not_foelnerCondition h.not_isParadoxical)

end MulAction
