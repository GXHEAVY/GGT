/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Presentation
public import Mathlib.Geometry.Group.WordProd

/-!
# Counting conjugates of relators

**Source.** Alonso et al., *Notes on word hyperbolic groups*,
[§2](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=19).
A filling records an upper bound on the number of conjugates. We allow a
relator or its inverse and count free cancellation at cost zero.
-/

@[expose] public section

namespace Group

variable {F : Type*} [Group F] {S : Set F} {x y : F} {m n : ℕ}

/-- A product of at most n conjugates of elements of S and their inverses.
For the free group on a generating family this is the usual area bound. -/
def HasAreaLE (S : Set F) (x : F) (n : ℕ) : Prop :=
  ∃ l : List F, l.length ≤ n ∧ l.prod = x ∧
    ∀ t ∈ l, ∃ a r : F, (r ∈ S ∨ r⁻¹ ∈ S) ∧ t = a * r * a⁻¹

namespace HasAreaLE

theorem one (S : Set F) : HasAreaLE S 1 0 := ⟨[], by simp⟩

theorem mono (h : HasAreaLE S x m) (hm : m ≤ n) : HasAreaLE S x n := by
  obtain ⟨l, hl, he, ha⟩ := h
  exact ⟨l, hl.trans hm, he, ha⟩

theorem mul (h : HasAreaLE S x m) (k : HasAreaLE S y n) : HasAreaLE S (x * y) (m + n) := by
  obtain ⟨l, hl, he, ha⟩ := h
  obtain ⟨p, hp, hf, hb⟩ := k
  refine ⟨l ++ p, by simpa using Nat.add_le_add hl hp, by simp [he, hf], ?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

theorem conjugate_relator {r : F} (hr : r ∈ S) (a : F) :
    HasAreaLE S (a * r * a⁻¹) 1 :=
  ⟨[a * r * a⁻¹], le_rfl, by simp, fun t ht ↦ ⟨a, r, Or.inl hr, List.mem_singleton.mp ht⟩⟩

theorem mem_normalClosure (h : HasAreaLE S x n) : x ∈ Subgroup.normalClosure S := by
  obtain ⟨l, _, rfl, ha⟩ := h
  apply Subgroup.list_prod_mem
  intro t ht
  obtain ⟨a, r, hr, rfl⟩ := ha t ht
  apply Subgroup.Normal.conj_mem
  rcases hr with hr | hr
  · exact Subgroup.subset_normalClosure hr
  · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_normalClosure hr)

end HasAreaLE

/-- Linear filling with constant C in the specified presentation. -/
def Presentation.HasLinearFilling {G ι : Type*} [Group G] (P : Presentation G ι)
    (C : ℕ) : Prop :=
  ∀ w : List (ι × Bool), P.toGenerators.wordProd w = 1 →
    HasAreaLE P.rel (FreeGroup.mk w) (C * w.length)

end Group
