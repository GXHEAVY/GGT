/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.EdgeSide
public import GGT.Tree.Action
public import GGT.Ends.OneEnded

/-!
# More than one end from a translation and finite edge stabilisers

**Source.** Calegari, *Combinatorial Foundations*,
[Thm. 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7).
We prove the splitting-to-ends implication for actions with a translating element.
Pulling a side of an edge back to the group gives a nontrivial almost invariant set.
-/

public section

namespace SimpleGraph

open Filter Set MulAction

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
    (ht : D.IsTree) (ha : D.InvariantUnder G)
    (hf : ∀ u v, D.Adj u v → Finite (stabilizer G (u, v)))

include ht ha hf in
/-- Almost every translate of a fixed walk stays on one side of an edge. -/
theorem IsTree.eventually_edgeSide_iff {x y : V} (h : D.Adj x y) (u v : V) :
    ∀ᶠ g : G in cofinite, g • u ∈ D.edgeSide x y ↔ g • v ∈ D.edgeSide x y := by
  have step {a b : V} (hab : D.Adj a b) :
      ∀ᶠ g : G in cofinite, g • a ∈ D.edgeSide x y → g • b ∈ D.edgeSide x y := by
    have := hf b a hab.symm
    apply (finite_smul_fiber G (b, a) (x, y)).eventually_cofinite_notMem.mono
    intro g hg hga
    by_contra hgb
    obtain ⟨he, he'⟩ := ht.crossing_edgeSide h ((ha g b a).mpr hab.symm) hgb hga
    exact hg (Prod.ext he he')
  obtain ⟨p⟩ := ht.connected u v
  induction p with
  | nil => exact Eventually.of_forall fun _ ↦ Iff.rfl
  | cons h _ ih =>
    filter_upwards [step h, step h.symm, ih] with g h₁ h₂ h₃
    exact (Iff.intro h₁ h₂).trans h₃

include ht ha hf in
theorem IsTree.almost_invariant_edgeSide {x y : V} (h : D.Adj x y)
    (o : V) (k : G) :
    ∀ᶠ g : G in cofinite, (g * k) • o ∈ D.edgeSide x y ↔ g • o ∈ D.edgeSide x y := by
  simpa only [mul_smul] using ht.eventually_edgeSide_iff ha hf h (k • o) o

variable {ha} {g : G} {l : ℤ → V} {m : ℕ}

/-- Positive powers and inverse powers escape on opposite sides of the same cut. -/
theorem TranslatesLine.infinite_sides (h : TranslatesLine (ha.aut g) l m) :
    {k : G | k • l 0 ∈ D.edgeSide (l 0) (l 1)}.Infinite ∧
      {k : G | k • l 0 ∈ D.edgeSide (l 0) (l 1)}ᶜ.Infinite := by
  have inj : Function.Injective (fun n : ℕ ↦ g ^ n) :=
    fun _ _ e ↦ h.pow_smul_injective 0 (congrArg (fun k : G ↦ k • l 0) e)
  constructor
  · apply Set.infinite_of_injective_forall_mem (inj.comp Nat.succ_injective)
    intro n
    change D.dist (g ^ n.succ • l 0) (l 1) < D.dist (g ^ n.succ • l 0) (l 0)
    rw [h.pow_smul, h.1.dist, h.1.dist, zero_add]
    have hp : 0 < (n.succ : ℤ) * m :=
      mul_pos (by omega) (by exact_mod_cast h.2.1)
    omega
  · apply Set.infinite_of_injective_forall_mem (inv_injective.comp inj)
    intro n
    have hn : (g ^ n)⁻¹ • l 0 = l (-(n : ℤ) * m) := by
      rw [inv_smul_eq_iff, h.pow_smul, neg_mul, neg_add_cancel]
    change ¬ D.dist ((g ^ n)⁻¹ • l 0) (l 1) < D.dist ((g ^ n)⁻¹ • l 0) (l 0)
    rw [hn, h.1.dist, h.1.dist, neg_mul]
    have hp : 0 ≤ (n : ℤ) * m := mul_nonneg (by omega) (by omega)
    omega

include ht hf in
theorem TranslatesLine.not_oneEnded (h : TranslatesLine (ha.aut g) l m) :
    ¬ Group.OneEnded G := by
  intro he
  have hadj : D.Adj (l 0) (l 1) := by rw [← dist_eq_one_iff_adj, h.1.dist]; decide
  have hs := he.finite_or_cofinite (S := {k : G | k • l 0 ∈ D.edgeSide (l 0) (l 1)})
    (ht.almost_invariant_edgeSide ha hf hadj (l 0))
  exact hs.elim h.infinite_sides.1 h.infinite_sides.2

include ht hf in
/-- A finite generating family gives at least two distinct ends. -/
theorem TranslatesLine.nontrivial_ends (h : TranslatesLine (ha.aut g) l m)
    {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    Nontrivial (mulCayley (range P.val)).end := by
  have : Infinite G := infinite_univ_iff.mp (h.infinite_sides.1.mono (subset_univ _))
  let := P.mulCayley_locallyFinite
  have hn := P.mulCayley_connected.exists_end
  apply not_subsingleton_iff_nontrivial.mp
  intro hs
  exact h.not_oneEnded ht hf (P.oneEnded_iff.mpr (Nat.card_eq_one_iff_unique.mpr ⟨hs, hn⟩))

end SimpleGraph
