/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BallEscape
public import GGT.Examples.StarProduct

/-!
# Losing and merging directions under finite deletions

**Source.** Krön, [Example 5, Figures 5a and 5d](https://arxiv.org/pdf/math/0010033#page=12),
compares ends of a countable clique and a line of cliques. We compute the effects
of forgetting infinite balls for a complete graph and a line of stars.
-/

@[expose] public section

open SimpleGraph Set PeriodicLine

namespace StarProduct

variable {U : Type*}

theorem ballEnds_line (a : ℤ) : Nat.card (line.BallEnd a) = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ (BallEnd.bijective_toEnd connected a))).trans card_ends

/-- For any locally finite connected graph, the product with a star
has as many ball directions as the original graph has vertex ends. -/
theorem star_equiv {V : Type*} {D : SimpleGraph V} [D.LocallyFinite]
    (c : D.Connected) (a : V) (o : U) :
    Nonempty ((D □ starGraph o).BallEnd (a, o) ≃ D.end) := by
  obtain ⟨F, _⟩ := (c.boxProd (connected_starGraph o)).exists_ballEnds_equiv
    c (a, o) a (f := Prod.fst) (quasiIsometry_fst c o)
  exact ⟨F.trans (Equiv.ofBijective _ (BallEnd.bijective_toEnd c a))⟩

theorem star_card {V : Type*} {D : SimpleGraph V} [D.LocallyFinite]
    (c : D.Connected) (a : V) (o : U) :
    Nat.card ((D □ starGraph o).BallEnd (a, o)) = Nat.card D.end := by
  obtain ⟨F⟩ := star_equiv c a o
  exact Nat.card_congr F

/-- A dominated end can still have exactly one direction above it. -/
theorem grid_star_unique [Infinite U] (o : U) (e : ((line □ line) □ starGraph o).end) :
    DominatesEnd ((0, 0), o) e ∧
      ∃! b : ((line □ line) □ starGraph o).BallEnd ((0, 0), o), b.toEnd = e := by
  have c := connected.boxProd connected
  let : (line □ line).LocallyFinite := fun x ↦ by
    have hf (n : ℤ) : (line.neighborSet n).Finite := Set.toFinite _
    have h : ((line □ line).neighborSet x).Finite := by
      rw [neighborSet_boxProd]
      exact ((hf _).prod (finite_singleton _)).union ((finite_singleton _).prod (hf _))
    exact h.fintype
  have he := (Nat.card_eq_one_iff_unique.mp (c.card_ends_boxProd (connected_starGraph o))).1
  obtain ⟨hb, ⟨b⟩⟩ := Nat.card_eq_one_iff_unique.mp
    ((star_card c (0, 0) o).trans (connected.card_ends_boxProd connected))
  exact ⟨dominates_center c o e _, b, he.elim _ _, fun d _ ↦ hb.elim d b⟩

theorem ballEnds_star (a : ℤ) (o : U) :
    Nat.card ((line □ starGraph o).BallEnd (a, o)) = 2 :=
  (star_card connected a o).trans card_ends

theorem star_not_injective [Infinite U] (a : ℤ) (o : U) :
    ¬ Function.Injective
      (BallEnd.toEnd : (line □ starGraph o).BallEnd (a, o) → (line □ starGraph o).end) := by
  intro hi
  have h := (Nat.card_eq_one_iff_unique.mp
    (connected.card_ends_boxProd (connected_starGraph o))).1
  have hn := hi.subsingleton
  have hp : 0 < Nat.card ((line □ starGraph o).BallEnd (a, o)) := by
    rw [ballEnds_star]
    decide
  have hc := Nat.card_eq_one_iff_unique.mpr ⟨hn, (Nat.card_pos_iff.mp hp).1⟩
  rw [ballEnds_star] at hc
  omega

theorem star_slice (a : ℤ) (o : U) (b : (line □ starGraph o).BallEnd (a, o)) :
    MapsBallEnd (sliceGate o) b b := by
  apply (connected.boxProd (connected_starGraph o)).mapsBallEnd_of_bounded (r := 1)
  intro x
  rw [dist_comm]
  exact displacement connected _ _

theorem no_ballEnds_complete (o : U) :
    IsEmpty ((⊤ : SimpleGraph U).BallEnd o) := by
  classical
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨x, hx⟩ := (b.part 1).nonempty
  have h := b.far 1 hx
  rw [dist_top] at h
  split at h <;> omega

theorem complete_one_end [Infinite U] : Nat.card (⊤ : SimpleGraph U).end = 1 := by
  apply card_ends_of_cofinite_component
  intro K
  obtain ⟨x, hx⟩ := K.finite_toSet.exists_notMem
  let C := (⊤ : SimpleGraph U).componentComplMk hx
  have hc : x ∈ C := componentComplMk_mem _ hx
  refine ⟨C, K.finite_toSet.subset fun y hy ↦ ?_⟩
  by_contra hn
  have h : x ≠ y := by rintro rfl; exact hy hc
  exact hy (ComponentCompl.mem_of_adj x y hc hn h)

theorem complete_not_surjective [Infinite U] (o : U) :
    ¬ Function.Surjective
      (BallEnd.toEnd : (⊤ : SimpleGraph U).BallEnd o → (⊤ : SimpleGraph U).end) := by
  intro h
  obtain ⟨e⟩ := (Nat.card_eq_one_iff_unique.mp (complete_one_end (U := U))).2
  obtain ⟨b, _⟩ := h e
  exact (no_ballEnds_complete o).false b

end StarProduct
