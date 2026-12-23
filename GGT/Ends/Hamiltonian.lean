/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Surjection
public import GGT.Ends.VirtuallyCyclic
public import GGT.GroupAction.Hamiltonian

/-!
# A bounded enumeration leaves at most two ends

**Source.** Brandon Seward, [necessity in Theorem 3.3](https://arxiv.org/pdf/1104.1231#page=8).
The integer line maps onto the graph by bounded steps. The induced map
on ends is surjective, though the positive and negative directions can merge.
-/

public section

open SimpleGraph Metric Multiplicative Set

namespace SimpleGraph.Connected

variable {V : Type*} {D : SimpleGraph V} [D.LocallyFinite] (c : D.Connected)

include c

theorem card_end_le_two_of_enumeration (e : ℤ ≃ V) {r : ℕ}
    (he : ∀ n, D.dist (e n) (e (n + 1)) ≤ r) : ENat.card D.end ≤ 2 := by
  let L := mulCayley (range Int.unitStep.val)
  let := Int.unitStep.mulCayley_locallyFinite
  let f := toAdd.trans e
  have hf (x : V) : {y | f y = x}.Finite :=
    (Set.finite_singleton x).preimage f.injective.injOn
  have ha (x y) (h : L.Adj x y) : D.dist (f x) (f y) ≤ r := by
    obtain ⟨_, _, ⟨i, rfl⟩, h'⟩ := (mulCayley_adj' _ _ _).mp h
    rcases h' with h' | h'
    · rw [← h']
      exact he x.toAdd
    · rw [h', SimpleGraph.dist_comm]
      exact he y.toAdd
  have hs (y : V) : ∃ x, D.dist (f x) y ≤ 0 := ⟨f.symm y, by simp⟩
  have hL : Nat.card L.end = 2 := Int.unitStep_geodesic.card_ends ofAdd.surjective
  have hp : 0 < Nat.card L.end := by omega
  have : Finite L.end := (Nat.card_pos_iff.mp hp).2
  let := Fintype.ofFinite L.end
  refine (Int.unitStep.mulCayley_connected.card_end_le_of_coarselyDense c hf ha hs).trans ?_
  change ENat.card L.end ≤ 2
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hL]
  simp

theorem card_end_le_two_of_transitiveIntAction :
    let := c.vertexMetric
    HasTransitiveIntAction V → ENat.card D.end ≤ 2 := by
  let := c.vertexMetric
  dsimp only
  intro h
  obtain ⟨e, _, he⟩ := c.hasTransitiveIntAction_iff.mp h
  exact c.card_end_le_two_of_enumeration e he

end SimpleGraph.Connected

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

theorem card_end_le_two_of_transitiveIntAction :
    let := P.normedGroup
    HasTransitiveIntAction G → ENat.card (mulCayley (range P.val)).end ≤ 2 := by
  let := P.mulCayley_locallyFinite
  have h := P.mulCayley_connected.card_end_le_two_of_transitiveIntAction
  rw [P.mulCayley_vertexMetric] at h
  exact h

end Group.Generators
