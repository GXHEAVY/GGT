/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.GroupAction.VertexStabilizers

/-!
# Two poles with infinitely many common neighbours

**Source.** Compare the fineness assumption of Martínez-Pedroza and Wise,
[Lemma 2.2](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5).
Every edge has trivial pointwise stabiliser. The pole stabiliser
is q-normal, but some group element interchanges the poles.
-/

open SimpleGraph MulAction Subgroup

set_option linter.privateModule false

namespace TwoPoles

abbrev G := Multiplicative ℤ × Equiv.Perm Bool
abbrev V := Bool ⊕ G
abbrev graph := completeBipartiteGraph Bool G
abbrev pole (i : Bool) : V := .inl i

local instance : SMul G V := ⟨fun g ↦ Sum.map g.2 (g * ·)⟩

local instance : MulAction G V where
  one_smul x := by
    change Sum.map (1 : G).2 ((1 : G) * ·) x = x
    cases x <;> simp
  mul_smul g h x := by
    change Sum.map (g * h).2 (g * h * ·) x = Sum.map g.2 (g * ·) (Sum.map h.2 (h * ·) x)
    cases x <;> simp [mul_assoc]

theorem connected : graph.Connected := by
  have adj (i : Bool) (g : G) : graph.Adj (pole i) (.inr g) := by
    simp [graph, pole, completeBipartiteGraph_adj]
  have reach (x : V) : graph.Reachable x (pole false) := by
    cases x with
    | inl i => exact (adj i 1).reachable.trans (adj false 1).symm.reachable
    | inr g => exact (adj false g).symm.reachable
  exact ⟨fun x y ↦ (reach x).trans (reach y).symm⟩

theorem invariant : graph.InvariantUnder G := by
  intro g x y
  change graph.Adj (Sum.map g.2 (g * ·) x) (Sum.map g.2 (g * ·) y) ↔ _
  cases x <;> cases y <;> simp [graph, completeBipartiteGraph_adj]

theorem free_edge (x y : V) (h : graph.Adj x y) (g : G) (hg : g ∈ stabilizer G (x, y)) :
    g = 1 := by
  have fixed (w : G) (he : g • (Sum.inr w : V) = Sum.inr w) : g = 1 := by
    have hw : g * w = w := Sum.inr.inj he
    exact mul_right_cancel (hw.trans (one_mul w).symm)
  have hx : g • x = x := congrArg Prod.fst (mem_stabilizer_iff.mp hg)
  have hy : g • y = y := congrArg Prod.snd (mem_stabilizer_iff.mp hg)
  cases x with
  | inr a => exact fixed a hx
  | inl i =>
    cases y with
    | inr b => exact fixed b hy
    | inl j => simp [graph, completeBipartiteGraph_adj] at h

theorem finite_edge (x y : V) (h : graph.Adj x y) : Finite (stabilizer G (x, y)) := by
  have he : stabilizer G (x, y) = ⊥ := eq_bot_iff.mpr fun g hg ↦ free_edge x y h g hg
  rw [he]
  infer_instance

theorem common (i j : Bool) : Infinite ↥(stabilizer G (pole i) ⊓ stabilizer G (pole j)) := by
  let f (z : Multiplicative ℤ) : ↥(stabilizer G (pole i) ⊓ stabilizer G (pole j)) :=
    ⟨(z, 1), mem_stabilizer_iff.mpr rfl, mem_stabilizer_iff.mpr rfl⟩
  exact Infinite.of_injective f fun _ _ e ↦ congrArg Prod.fst (congrArg Subtype.val e)

example : (graph.vertexInterval (pole false) (pole true)).Infinite := by
  intro h
  have := connected.finite_stabilizer_inf invariant finite_edge
    (show pole false ≠ pole true by simp [pole]) h
  have := common false true
  exact _root_.not_finite ↥(stabilizer G (pole false) ⊓ stabilizer G (pole true))

example : (stabilizer G (pole false)).IsQNormal := by
  have hi := common false false
  rw [inf_idem] at hi
  refine ⟨hi, top_unique ?_⟩
  intro g _
  apply Subgroup.subset_closure
  change Infinite ↥(stabilizer G (pole false) ⊓
    (stabilizer G (pole false)).map (MulAut.conj g).toMonoidHom)
  rw [← stabilizer_smul_eq_stabilizer_map_conj]
  exact common false (g.2 false)

example : ∃ g : G, g • pole false ≠ pole false := by
  refine ⟨(1, Equiv.swap false true), ?_⟩
  change pole (Equiv.swap false true false) ≠ pole false
  simp [pole]

end TwoPoles
