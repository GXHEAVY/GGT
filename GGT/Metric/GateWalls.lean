/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Halfspace

/-!
# Which walls separate a vertex from its gate?

**Source.** [Petyt and Zalloum, §2, p. 9, before Lemma 2.1](https://arxiv.org/pdf/2404.12057#page=9)
give three descriptions of a gate in a CAT(0) cube complex. We prove the wall
criterion in any connected graph with an exact wall map, assuming membership
in the target and without assuming that gates always exist.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {s : Set V} {x a : V}

/-- A label is forced if reaching any vertex of the target changes its value. -/
def forcedWalls (W : V → Set ι) (x : V) (s : Set V) : Set ι :=
  {i | ∀ b ∈ s, i ∈ W x ∆ W b}

/-- A gate changes exactly the forced labels. The membership condition matters
even for nonempty targets, since the prescribed row may be absent there. -/
theorem IsWallMap.isGate_iff (h : D.IsWallMap W) (c : D.Connected) :
    D.IsGate s x a ↔ a ∈ s ∧ W x ∆ W a = forcedWalls W x s := by
  constructor
  · rintro ⟨ha, hg⟩
    refine ⟨ha, Set.Subset.antisymm ?_ fun i hi ↦ hi a ha⟩
    intro i hi b hb
    have hd := (Set.disjoint_left.mp ((h.mem_vertexInterval_iff c).mp (hg b hb))) hi
    simp only [mem_symmDiff] at hi hd ⊢
    tauto
  · rintro ⟨ha, he⟩
    refine ⟨ha, fun b hb ↦ (h.mem_vertexInterval_iff c).mpr (Set.disjoint_left.mpr ?_)⟩
    intro i hi hi'
    have hf : i ∈ forcedWalls W x s := he ▸ hi
    have := hf b hb
    simp only [mem_symmDiff] at hi hi' this
    tauto

theorem IsGate.dist_eq_forcedWalls (g : D.IsGate s x a)
    (h : D.IsWallMap W) (c : D.Connected) :
    D.dist x a = (forcedWalls W x s).ncard := by
  rw [h.dist_eq c, ((h.isGate_iff c).mp g).2]

/-- The projection keeps a coordinate exactly when its current value occurs
somewhere in the target. Different coordinates may use different witnesses. -/
theorem IsGate.agree_iff (g : D.IsGate s x a) (h : D.IsWallMap W) (c : D.Connected)
    (i : ι) : (i ∈ W x ↔ i ∈ W a) ↔ ∃ b ∈ s, (i ∈ W x ↔ i ∈ W b) := by
  refine ⟨fun he ↦ ⟨a, g.1, he⟩, ?_⟩
  rintro ⟨b, hb, he⟩
  by_contra hn
  have hi : i ∈ W x ∆ W a := by rw [mem_symmDiff]; tauto
  rw [((h.isGate_iff c).mp g).2] at hi
  have := hi b hb
  rw [mem_symmDiff] at this
  tauto

end SimpleGraph
