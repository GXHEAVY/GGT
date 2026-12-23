/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.GraphOrbit
public import GGT.Tree.FixedPoint
public import GGT.Tree.Axis

/-!
# Finite subgroups and translations for tree actions

**Source.** *Groups acting on trees*,
[Lemma 4.12 and Exercise 4.14](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
We work on vertices and make the exclusion of inversions explicit.
-/

@[expose] public section

namespace SimpleGraph

open MulAction

variable {V G : Type*} {D : SimpleGraph V} [Group G] [MulAction G V]

/-- The graph automorphism induced by one group element. -/
def InvariantUnder.aut (ha : D.InvariantUnder G) (g : G) : D ≃g D where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := ha g _ _

/-- Iterating the translating element adds a multiple of its step. -/
theorem TranslatesLine.pow_smul {ha : D.InvariantUnder G} {g : G} {l : ℤ → V} {m : ℕ}
    (h : TranslatesLine (ha.aut g) l m) (i : ℤ) (n : ℕ) :
    g ^ n • l i = l (i + n * (m : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih]
    simpa [add_mul, add_assoc] using! h.2.2 (i + n * (m : ℤ))

/-- Distinct powers send an axis vertex to distinct orbit points. -/
theorem TranslatesLine.pow_smul_injective {ha : D.InvariantUnder G} {g : G}
    {l : ℤ → V} {m : ℕ} (h : TranslatesLine (ha.aut g) l m) (i : ℤ) :
    Function.Injective (fun n : ℕ ↦ g ^ n • l i) := by
  intro n k e
  change g ^ n • l i = g ^ k • l i at e
  rw [h.pow_smul, h.pow_smul, h.1.injective.eq_iff, add_right_inj] at e
  exact Int.ofNat_injective (mul_right_cancel₀ (Int.ofNat_ne_zero.mpr h.2.1.ne') e)

theorem TranslatesLine.infinite_orbit {ha : D.InvariantUnder G} {g : G} {l : ℤ → V} {m : ℕ}
    (h : TranslatesLine (ha.aut g) l m) (i : ℤ) : Infinite (orbit G (l i)) := by
  apply Infinite.of_injective (fun n : ℕ ↦ (⟨g ^ n • l i, g ^ n, rfl⟩ : orbit G (l i)))
  exact fun _ _ he ↦ h.pow_smul_injective i (congrArg Subtype.val he)

theorem IsTree.translates_iff_no_fixed (t : D.IsTree) {g : D ≃g D}
    (hi : ¬ InvertsEdge g) :
    (∃ l m, TranslatesLine g l m) ↔ ¬ ∃ x, g x = x := by
  constructor
  · rintro ⟨l, m, hl⟩ ⟨x, hx⟩
    exact hl.no_fixed t x hx
  · intro hf
    rcases t.automorphism_cases g with he | he | ⟨l, m, hl, _⟩
    · exact (hf he).elim
    · exact (hi he).elim
    · exact ⟨l, m, hl⟩

/-- Only the elements of the finite subgroup need act without inversions. -/
theorem IsTree.finite_subgroup_le_stabilizer (t : D.IsTree) (ha : D.InvariantUnder G)
    (K : Subgroup G) [Finite K] (hi : ∀ k ∈ K, ¬ InvertsEdge (ha.aut k)) :
    ∃ x : V, K ≤ stabilizer G x := by
  obtain ⟨v⟩ := t.connected.nonempty
  let S := Set.range (fun k : K ↦ (k : G) • v)
  have hs : S.Nonempty := Set.range_nonempty _
  obtain ⟨r, hr⟩ := ((Set.finite_range (fun k : K ↦ (k : G) • v)).image
    (D.dist v)).bddAbove
  obtain ⟨x, hx⟩ := t.exists_fixed_of_bounded hs ⟨v, r, fun _ h ↦ hr (Set.mem_image_of_mem _ h)⟩
  refine ⟨x, fun k hk ↦ hx (ha.aut k) ?_ (hi k hk)⟩
  let u : K := ⟨k, hk⟩
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨u * a, mul_smul k (a : G) v⟩
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨u⁻¹ * a, rfl⟩, ?_⟩
    change k • ((k⁻¹ * (a : G)) • v) = _
    rw [← mul_smul, mul_inv_cancel_left]

end SimpleGraph
