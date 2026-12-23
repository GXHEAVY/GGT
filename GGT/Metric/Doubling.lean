/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Graph
public import GGT.Tree.Expansion
public import GGT.Combinatorics.Matching

/-!
# Doubling finite sets and matching two copies of a graph

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Definition 30 and Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19).
We work at an integer radius in the graph metric. Hall gives the injection
and the relational Schröder–Bernstein theorem makes it bijective.
-/

@[expose] public section

namespace SimpleGraph

open Set

variable {V : Type*} {D : SimpleGraph V}

/-- Each finite set has at least twice as many vertices within distance r.
This is the doubling condition for nonamenability. -/
def DoublesAt (D : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, ∃ t : Finset V, 2 * s.card ≤ t.card ∧ ∀ y ∈ t, ∃ x ∈ s, D.dist x y ≤ r

/-- If the external boundary has at least a 1/k fraction of the size
of every finite set, k successive enlargements suffice for doubling. -/
theorem Connected.doublesAt_of_expansion (c : D.Connected) [D.LocallyFinite]
    {k : ℕ} (hk : 0 < k) (h : ∀ s : Finset V, s.card ≤ (D.externalBoundary s).ncard * k) :
    D.DoublesAt k := by
  classical
  intro s
  have aux (n : ℕ) : ∃ t : Finset V, s ⊆ t ∧ s.card * (k + n) ≤ t.card * k ∧
      ∀ y ∈ t, ∃ x ∈ s, D.dist x y ≤ n := by
    induction n with
    | zero => exact ⟨s, le_rfl, by simp, fun y hy ↦ ⟨y, hy, by simp⟩⟩
    | succ n ih =>
      obtain ⟨t, hst, ht, hd⟩ := ih
      have hf := finite_externalBoundary (D := D) (fun _ ↦ Set.toFinite _) t.finite_toSet
      let B := hf.toFinset
      have hb (y : V) : y ∈ B ↔ y ∈ D.externalBoundary t := hf.mem_toFinset
      refine ⟨t ∪ B, hst.trans Finset.subset_union_left, ?_, fun y hy ↦ ?_⟩
      · have hdis : Disjoint t B :=
          Finset.disjoint_left.mpr fun y hy hy' ↦ ((hb y).mp hy').2 hy
        have he : B.card = (D.externalBoundary t).ncard := by
          rw [← ncard_coe_finset, show (B : Set V) = _ from hf.coe_toFinset]
        rw [Finset.card_union_of_disjoint hdis, he, Nat.add_mul, ← Nat.add_assoc,
          Nat.mul_add s.card (k + n), Nat.mul_one]
        exact Nat.add_le_add ht ((Finset.card_le_card hst).trans (h t))
      · rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨x, hx, he⟩ := hd y hy
          exact ⟨x, hx, he.trans (Nat.le_succ _)⟩
        obtain ⟨z, hz, ha⟩ := (mem_externalBoundary.mp ((hb y).mp hy)).1
        obtain ⟨x, hx, he⟩ := hd z hz
        exact ⟨x, hx, c.dist_triangle.trans (Nat.add_le_add he (dist_eq_one_iff_adj.mpr ha).le)⟩
  obtain ⟨t, _, ht, hd⟩ := aux k
  refine ⟨t, Nat.le_of_mul_le_mul_right ?_ hk, hd⟩
  rwa [mul_comm 2, mul_assoc, two_mul]

/-- Any bounded displacement matching gives the corresponding doubling inequality. -/
theorem doublesAt_of_injective {r : ℕ} {f : Bool × V → V} (hi : Function.Injective f)
    (hd : ∀ p, D.dist p.2 (f p) ≤ r) : D.DoublesAt r := by
  classical
  intro s
  refine ⟨(Finset.univ ×ˢ s).image f, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hi]
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨p.2, (Finset.mem_product.mp hp).2, hd p⟩

/-- A perfect matching at the same radius. The two copies of each vertex
may move independently. -/
theorem Connected.doublesAt_iff (c : D.Connected) [D.LocallyFinite] (r : ℕ) :
    D.DoublesAt r ↔ ∃ f : Bool × V ≃ V, ∀ p, D.dist p.2 (f p) ≤ r := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ doublesAt_of_injective f.injective hf⟩
  refine Set.exists_equiv_two_copies (fun x y ↦ D.dist x y ≤ r) (by simp) ?_ h
  intro x
  simpa only [dist_comm (u := x)] using c.finite_closedBall x r

end SimpleGraph
