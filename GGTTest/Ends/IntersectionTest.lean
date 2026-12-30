/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.SubgroupLimit
import GGT.Examples.Ladder
import GGT.Examples.LineAutomorphisms

/-!
# Common limit classes with an infinite generating set

**Source.** Compare Minasyan,
[Lemma 9.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48).
We test the role of finite displacement sets on an additive Cayley graph.
-/

open SimpleGraph PeriodicLine Set

set_option linter.privateModule false

namespace IntersectionTest

abbrev D := line □ (⊤ : SimpleGraph ℤ)
theorem c : D.Connected := connected.boxProd connected_top

def jumps : Set (ℤ × ℤ) := {p | p = (1, 0) ∨ p.1 = 0 ∧ p.2 ≠ 0}

theorem infinite : jumps.Infinite := by
  have hi : Function.Injective (fun n : ℕ ↦ ((0 : ℤ), (n : ℤ) + 1)) := by
    intro i j h
    simpa using h
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact Or.inr ⟨rfl, by simp; omega⟩

theorem cayley : D = addCayley jumps := by
  ext ⟨x, y⟩ ⟨a, b⟩
  simp only [D, boxProd_adj, line_adj, top_adj, addCayley_adj, jumps, mem_ofPred_eq,
    Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.ext_iff, ne_eq]
  omega

def horizontal : AddSubgroup (ℤ × ℤ) where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change a.2 + b.2 = 0
    omega
  neg_mem' := by
    intro a ha
    exact neg_eq_zero.mpr ha

def diagonal : AddSubgroup (ℤ × ℤ) where
  carrier := {x | x.1 = x.2}
  zero_mem' := rfl
  add_mem' := fun ha hb ↦ congrArg₂ (· + ·) ha hb
  neg_mem' := fun ha ↦ congrArg Neg.neg ha

theorem dense (f : ℤ → ℤ) (z : ℤ × ℤ) : D.dist z (z.1, f z.1) ≤ 1 := by
  rw [connected.dist_boxProd connected_top, dist_self, dist_top]
  split <;> decide

theorem qc (S : Set (ℤ × ℤ)) (f : ℤ → ℤ) (hs : ∀ i, (i, f i) ∈ S) :
    D.IsQuasiconvex 1 S := by
  intro x _ y _
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z _ ↦ ⟨_, hs _, dense f z⟩⟩

theorem axis : D.IsQuasiconvex 1 horizontal := qc _ (fun _ ↦ 0) fun _ ↦ rfl
theorem slope : D.IsQuasiconvex 1 diagonal := qc _ id fun _ ↦ rfl

theorem lineDist (i j : ℤ) : line.dist i j = (j - i).natAbs := geodesic.dist i j

def run : D.GromovSeq (0, 0) := by
  refine ⟨fun n ↦ (n, 0), fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  simp only [connected.dist_boxProd connected_top, dist_self, lineDist]
  omega

example : (GromovBoundary.mk run).Represented horizontal ∧
    (GromovBoundary.mk run).Represented diagonal ∧
    ¬(GromovBoundary.mk run).Represented (↑(horizontal ⊓ diagonal) : Set (ℤ × ℤ)) := by
  have h : (GromovBoundary.mk run).Represented horizontal := ⟨run, rfl, fun _ ↦ rfl⟩
  refine ⟨h, h.of_near c (K := 1) (fun z _ ↦ ⟨_, show (z.1, z.1) ∈ diagonal from rfl,
    dist_comm.trans_le (dense id z)⟩), ?_⟩
  rintro ⟨r, _, hr⟩
  obtain ⟨i, hi⟩ := r.property 0
  have h₀ : r.val i = (0, 0) := by
    have h₁ : (r.val i).2 = 0 := (hr i).1
    have h₂ : (r.val i).1 = (r.val i).2 := (hr i).2
    exact Prod.ext (h₂.trans h₁) h₁
  have := hi i le_rfl i le_rfl
  simp [h₀] at this

example : ∃ C, D.HasThinTriangles C :=
  ⟨_, c.hasThinTriangles_of_bound (isTree.complete_factor_bound (W := ℤ))⟩

end IntersectionTest
