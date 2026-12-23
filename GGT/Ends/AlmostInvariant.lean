/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group

/-!
# Functions invariant under right translations off finite sets

**Source.** Conner and Mihalik,
[Proposition 4.1](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=8).
We express the coset argument with a function taking values in any type.
The application labels each vertex by its component after a finite cut.
-/

public section

namespace Subgroup

open Filter Set
open scoped Pointwise

variable {G X : Type*} [Group G] {H : Subgroup G} {f : G → X}

/-- Except for finitely many left cosets, the function is constant on each coset. -/
theorem FG.exists_finite_exceptional_cosets (hfg : H.FG)
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x) :
    ∃ B : Set (G ⧸ H), B.Finite ∧
      ∀ x : G, (x : G ⧸ H) ∉ B → ∀ h ∈ H, f (x * h) = f x := by
  obtain ⟨S, hs, hS⟩ := H.fg_iff.mp hfg
  have he : ∀ᶠ x in cofinite, ∀ s ∈ S, f (x * s) = f x :=
    (eventually_all_finite hS).mpr fun s _ ↦ hf s
  let B := QuotientGroup.mk (s := H) '' {x | ¬ ∀ s ∈ S, f (x * s) = f x}
  refine ⟨B, (eventually_cofinite.mp he).image _, ?_⟩
  have step (x : G) (hx : (x : G ⧸ H) ∉ B) : ∀ s ∈ S, f (x * s) = f x :=
    of_not_not fun h ↦ hx ⟨x, h, rfl⟩
  intro x hx h hh
  rw [← hs] at hh
  induction hh using Subgroup.closure_induction generalizing x with
  | mem g hg => exact step x hx g hg
  | one => rw [mul_one]
  | mul a b ha _ ia ib =>
    rw [← mul_assoc, ib (x * a) (by rwa [QuotientGroup.mk_mul_of_mem x (hs ▸ ha)]), ia x hx]
  | inv a ha ia =>
    have hm : a ∈ H := hs ▸ ha
    simpa using (ia (x * a⁻¹) (by rwa [QuotientGroup.mk_mul_of_mem x (H.inv_mem hm)])).symm

/-- Two constant cosets have the same value if conjugate intersections are infinite. -/
theorem eq_of_infinite_conjugate_intersections
    (hi : ∀ g : G, Infinite ↥(H ⊓ MulAut.conj g • H))
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x)
    (x y : G) (hx : ∀ h ∈ H, f (x * h) = f x) (hy : ∀ h ∈ H, f (y * h) = f y) :
    f x = f y := by
  let g := x⁻¹ * y
  let J := H ⊓ MulAut.conj g • H
  have : Infinite J := hi g
  have inj : Function.Injective (fun k : J ↦ x * k.val) :=
    (mul_right_injective x).comp Subtype.val_injective
  obtain ⟨k, hk⟩ := (inj.tendsto_cofinite.eventually (hf g)).exists
  have he : g⁻¹ * k.val * g ∈ H := by
    have hm := mem_pointwise_smul_iff_inv_smul_mem.mp k.property.2
    simpa [MulAut.smul_def, MulAut.conj_apply] using hm
  have hxy : x * g = y := mul_inv_cancel_left _ _
  change f (x * k.val * g) = f (x * k.val) at hk
  rw [hx _ k.property.1] at hk
  rw [← hk, ← hy _ he, ← hxy]
  congr 1
  group

/-- Right translations preserve the value off finite sets, so a finite list of
representatives suffices to move almost every point out of the exceptional cosets. -/
theorem FG.eventually_constant_of_infinite_intersections [Infinite (G ⧸ H)] (hfg : H.FG)
    (hi : ∀ g : G, Infinite ↥(H ⊓ MulAut.conj g • H))
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x) :
    ∃ a, ∀ᶠ x in cofinite, f x = a := by
  obtain ⟨B, hB, good⟩ := hfg.exists_finite_exceptional_cosets hf
  obtain ⟨q, hq⟩ := hB.exists_notMem
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨T, _, hT, ht⟩ := (Set.infinite_univ (α := G ⧸ H)).exists_subset_ncard_eq (B.ncard + 1)
  have he : ∀ᶠ x in cofinite, ∀ t ∈ T, f (x * t.out) = f x :=
    (eventually_all_finite hT).mpr fun t _ ↦ hf t.out
  refine ⟨f y, he.mono ?_⟩
  intro x hx
  have hex : ∃ t ∈ T, x • t ∉ B := by
    by_contra! h
    have := Set.ncard_le_ncard_of_injOn (x • ·) h (MulAction.injective x).injOn hB
    omega
  obtain ⟨t, ht, hxt⟩ := hex
  have hm : (↑(x * t.out) : G ⧸ H) ∉ B := by
    change x • (↑t.out : G ⧸ H) ∉ B
    rwa [show (↑t.out : G ⧸ H) = t from Quotient.out_eq t]
  rw [← hx t ht]
  exact eq_of_infinite_conjugate_intersections hi hf _ _ (good _ hm) (good _ hq)

end Subgroup
