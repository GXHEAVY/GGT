/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GateImageWalls

/-!
# Projection order on two disjoint edges

**Source.** Dress and Scharlau,
[Theorem (c) and proof, pp. 116–117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=125).
Our five-vertex example tests what happens if the two steps in the proof
are applied to an input outside the first set. The common crossing rule of
[Behrstock, Hagen and Sisto, proof of Lemma 2.6](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=15)
motivates using this failure as an obstruction to exact wall coordinates.
-/

@[expose] public section

open SimpleGraph Sum

namespace GateOrder

abbrev Vertex := Fin 2 ⊕ Fin 3
abbrev graph := completeBipartiteGraph (Fin 2) (Fin 3)

private def cost (x y : Vertex) : ℕ :=
  if x = y then 0 else if x.isLeft = y.isLeft then 2 else 1

private theorem length_eq (x y : Vertex) : graph.edist x y = ↑(cost x y) := by
  unfold cost
  split
  · rename_i e
    simp [e]
  rename_i hne
  split
  · rename_i he
    rw [Nat.cast_ofNat, edist_eq_two_iff]
    refine ⟨hne, ?_, ?_⟩
    · cases x <;> cases y <;> simp_all [graph, completeBipartiteGraph]
    · cases x with
      | inl i =>
        exact ⟨inr 0, by cases y <;> simp_all [commonNeighbors, graph, completeBipartiteGraph]⟩
      | inr j =>
        exact ⟨inl 0, by cases y <;> simp_all [commonNeighbors, graph, completeBipartiteGraph]⟩
  · rw [Nat.cast_one, edist_eq_one_iff_adj]
    cases x <;> cases y <;> simp_all [graph, completeBipartiteGraph]

theorem connected : graph.Connected := by
  refine ⟨fun x y ↦ reachable_of_edist_ne_top ?_⟩
  rw [length_eq]
  simp

private theorem distance (x y : Vertex) : graph.dist x y = cost x y := by
  rw [SimpleGraph.dist, length_eq, ENat.toNat_natCast]

def first : Set Vertex := {inl 0, inr 0}
def second : Set Vertex := {inl 1, inr 1}

theorem gated : (∀ x, ∃ a, graph.IsGate first x a) ∧
    (∀ x, ∃ b, graph.IsGate second x b) := by
  simp only [IsGate, connected.mem_vertexInterval, distance, first, second,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +kernel

theorem image_eq : graph.gateImage first second = first := by
  ext a
  revert a
  simp only [gateImage, Set.mem_ofPred_eq, IsGate, connected.mem_vertexInterval, distance,
    first, second, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +kernel

/-- From the extra vertex the two steps end at the wrong end of the first edge. -/
theorem two_steps_fail :
    graph.IsGate second (inr 2) (inl 1) ∧ graph.IsGate first (inl 1) (inr 0) ∧
    graph.IsGate (graph.gateImage first second) (inr 2) (inl 0) ∧
    ¬ graph.IsGate (graph.gateImage first second) (inr 2) (inr 0) := by
  rw [image_eq]
  simp only [IsGate, connected.mem_vertexInterval, distance, first, second,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  decide +kernel

/-- The failure of the two projections obstructs every choice of exact wall labels. -/
theorem no_wallMap {ι : Type*} (W : Vertex → Set ι) : ¬ graph.IsWallMap W := by
  intro h
  obtain ⟨q, p, _, hn⟩ := two_steps_fail
  exact hn (h.gateImage_two_steps connected q p)

end GateOrder
