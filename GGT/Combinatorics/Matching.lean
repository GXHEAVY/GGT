/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
public import Mathlib.Data.Set.Finite.Basic

/-!
# Matching finitely many copies by a relation

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19).
We use the same Hall argument for metric neighbourhoods and finite families
of transformations. For the irreflexive case, see also Schneider,
[proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5).
-/

public section

/-- Hall's condition with multiplicity. Each point has finitely many possible images. -/
theorem Set.exists_injective_copies {V : Type*} (ι : Type*) [Fintype ι] (R : V → V → Prop)
    (hf : ∀ x, {y | R x y}.Finite)
    (h : ∀ s : Finset V, ∃ t : Finset V, Fintype.card ι * s.card ≤ t.card ∧
      ∀ y ∈ t, ∃ x ∈ s, R x y) :
    ∃ f : ι × V → V, Function.Injective f ∧ ∀ p, R p.2 (f p) := by
  classical
  let B (p : ι × V) := (hf p.2).toFinset
  have hall (s : Finset (ι × V)) : s.card ≤ (s.biUnion B).card := by
    obtain ⟨t, ht, hd⟩ := h (s.image Prod.snd)
    have hs : s ⊆ Finset.univ ×ˢ s.image Prod.snd :=
      fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have hle := Finset.card_le_card hs
    rw [Finset.card_product, Finset.card_univ] at hle
    refine (hle.trans ht).trans (Finset.card_le_card ?_)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hd y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, hp, (hf p.2).mem_toFinset.mpr hxy⟩
  obtain ⟨f, hi, hfi⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective B).mp hall
  exact ⟨f, hi, fun p ↦ (hf p.2).mem_toFinset.mp (hfi p)⟩

/-- A symmetric relation need not contain the diagonal. A single copy of
the forward injection gives the reverse matching. -/
theorem Set.exists_equiv_copies {V : Type*} (ι : Type*) [Fintype ι] [Nonempty ι]
    (R : V → V → Prop) (hs : ∀ x y, R x y → R y x) (hf : ∀ x, {y | R x y}.Finite)
    (h : ∀ s : Finset V, ∃ t : Finset V, Fintype.card ι * s.card ≤ t.card ∧
      ∀ y ∈ t, ∃ x ∈ s, R x y) :
    ∃ f : ι × V ≃ V, ∀ p, R p.2 (f p) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨f, hi, hfi⟩ := Set.exists_injective_copies ι R hf h
  have hg : Function.Injective (fun x : V ↦ (i, f (i, x))) :=
    fun _ _ he ↦ congrArg Prod.snd (hi (congrArg Prod.snd he))
  obtain ⟨u, hu, hd⟩ := Function.Embedding.schroeder_bernstein_of_rel hi hg
    (fun p y ↦ R p.2 y) hfi (fun y ↦ hs _ _ (hfi (i, y)))
  exact ⟨Equiv.ofBijective u hu, hd⟩

/-- If every finite set has twice as many possible destinations and each
point has finitely many, match two copies to one. Reflexivity supplies
the reverse injection for the relational Schröder–Bernstein theorem. -/
theorem Set.exists_equiv_two_copies {V : Type*} (R : V → V → Prop)
    (hr : ∀ x, R x x) (hf : ∀ x, {y | R x y}.Finite)
    (h : ∀ s : Finset V, ∃ t : Finset V, 2 * s.card ≤ t.card ∧ ∀ y ∈ t, ∃ x ∈ s, R x y) :
    ∃ f : Bool × V ≃ V, ∀ p, R p.2 (f p) := by
  obtain ⟨f, hi, hfi⟩ := Set.exists_injective_copies Bool R hf (by simpa using h)
  have hg : Function.Injective (fun x : V ↦ (false, x)) :=
    fun _ _ he ↦ congrArg Prod.snd he
  obtain ⟨u, hu, hd⟩ := Function.Embedding.schroeder_bernstein_of_rel hi hg
    (fun p y ↦ R p.2 y) hfi hr
  exact ⟨Equiv.ofBijective u hu, hd⟩
