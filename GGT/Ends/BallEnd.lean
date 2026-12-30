/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Map

/-!
# Coherent components outside balls

**Source.** Krön, [§5, p. 9](https://arxiv.org/pdf/math/0010033#page=9),
uses vertex boundaries of finite diameter to compare metric rays. We study
compatible components outside closed balls directly. We compare them with
Mathlib's finite vertex deletions without assuming a ray representation.
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V}

/-- In a connected graph select a component after deleting each closed
ball about the basepoint, compatibly with enlargement. -/
@[ext]
structure BallEnd (D : SimpleGraph V) (o : V) where
  part : ∀ n : ℕ, D.ComponentCompl {x | D.dist x o ≤ n}
  nested : ∀ {m n}, m ≤ n → (part n).supp ⊆ (part m).supp

/-- An entire component which avoids a deletion lies in one surviving component. -/
theorem ComponentCompl.exists_cover {K L : Set V} (C : D.ComponentCompl K)
    (h : ∀ x ∈ C.supp, x ∉ L) :
    ∃ A : D.ComponentCompl L, C.supp ⊆ A.supp := by
  obtain ⟨x, hx⟩ := C.nonempty
  let A := D.componentComplMk (h x hx)
  have step (u v : V) (hv : v ∉ K) (ha : D.Adj u v) :
      u ∈ C ∧ u ∈ A → v ∈ C ∧ v ∈ A := by
    rintro ⟨hc, he⟩
    have ht := mem_of_adj u v hc hv ha
    exact ⟨ht, mem_of_adj u v he (h v ht) ha⟩
  refine ⟨A, fun y hy ↦ ?_⟩
  have he := eq_of_mem (fun z ↦ z ∈ C ∧ z ∈ A)
    (fun u v hu hv ha ↦ propext ⟨step u v hv ha, step v u hu ha.symm⟩) hx hy
  exact (he.mp ⟨hx, D.componentComplMk_mem (h x hx)⟩).2

namespace BallEnd

theorem far (b : D.BallEnd o) (n : ℕ) {x : V} (hx : x ∈ (b.part n).supp) :
    n < D.dist x o :=
  lt_of_not_ge hx.choose

theorem common (b : D.BallEnd o) (n m : ℕ) :
    ∃ x, x ∈ (b.part n).supp ∧ x ∈ (b.part m).supp := by
  obtain ⟨x, hx⟩ := (b.part (max n m)).nonempty
  exact ⟨x, b.nested (le_max_left _ _) hx, b.nested (le_max_right _ _) hx⟩

/-- The comparison with a finite-cut end forgets the extra tests on infinite balls. -/
def LiesOver (b : D.BallEnd o) (e : D.end) : Prop :=
  ∀ K : Finset V, ∃ n, (b.part n).supp ⊆ (e.val (op K)).supp

theorem LiesOver.unique {b : D.BallEnd o} {e d : D.end}
    (h : b.LiesOver e) (g : b.LiesOver d) : e = d := by
  apply Subtype.ext
  funext K
  obtain ⟨n, hn⟩ := h K.unop
  obtain ⟨m, hm⟩ := g K.unop
  obtain ⟨x, hx, hy⟩ := b.common n m
  exact (hn hx).choose_spec.symm.trans (hm hy).choose_spec

theorem exists_liesOver (b : D.BallEnd o) : ∃ e : D.end, b.LiesOver e := by
  classical
  have h (K : Finset V) : ∃ C : D.ComponentCompl (K : Set V), ∃ n,
      (b.part n).supp ⊆ C.supp := by
    let n := K.sup fun x ↦ D.dist x o
    have hi : (K : Set V) ⊆ {x | D.dist x o ≤ n} :=
      fun x hx ↦ Finset.le_sup (f := fun z ↦ D.dist z o) hx
    exact ⟨(b.part n).hom hi, n, (b.part n).subset_hom hi⟩
  choose C n hn using h
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, fun K ↦ ⟨n K, hn K⟩⟩
  intro K M g
  obtain ⟨x, hx, hy⟩ := b.common (n K.unop) (n M.unop)
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom g) _).mpr
    (Set.not_disjoint_iff.mpr ⟨x, hn _ hx, hn _ hy⟩)

noncomputable def toEnd (b : D.BallEnd o) : D.end := b.exists_liesOver.choose

theorem liesOver_toEnd (b : D.BallEnd o) : b.LiesOver b.toEnd := b.exists_liesOver.choose_spec

end BallEnd
end SimpleGraph
