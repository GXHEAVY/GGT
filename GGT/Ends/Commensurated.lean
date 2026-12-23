/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.AlmostInvariant
public import GGT.Ends.Components
public import GGT.Ends.Cayley
public import GGT.GroupAction.Commensurated

/-!
# One end from infinite intersections with conjugates

**Source.** Conner and Mihalik,
[Proposition 4.1 and Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=8).
We prove the one-end conclusion. Semistability at infinity is separate.
-/

public section

open SimpleGraph Filter Set Subgroup
open scoped Pointwise

variable {G ι : Type*} [Group G] {H : Subgroup G}

/-- Commensurability with an infinite subgroup forces an infinite intersection. -/
theorem Subgroup.Commensurable.infinite_inf {K : Subgroup G}
    [Infinite H] (h : K.Commensurable H) : Infinite ↥(H ⊓ K) := by
  have := h.1
  have hi : Infinite (K.subgroupOf H) := by
    rw [← not_finite_iff_infinite]
    intro hf
    have := (finite_iff_finite_and_finiteIndex (K.subgroupOf H)).mpr ⟨hf, inferInstance⟩
    exact _root_.not_finite H
  exact Infinite.of_injective (fun x : K.subgroupOf H ↦
    (⟨x.val.val, x.val.property, x.property⟩ : ↥(H ⊓ K)))
    (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun x : ↥(H ⊓ K) ↦ x.val) e)))

namespace Group.Generators

variable (P : Generators G ι)

/-- For any fixed displacement, only finitely many starting points can encounter
a given finite cut along a translate of a fixed walk. -/
theorem eventually_component_eq (K : Finset G) (g : G) :
    ∀ᶠ x in cofinite, {C : (mulCayley (range P.val)).ComponentCompl K | x * g ∈ C} =
      {C : (mulCayley (range P.val)).ComponentCompl K | x ∈ C} := by
  let D := mulCayley (range P.val)
  let label (x : G) := {C : D.ComponentCompl K | x ∈ C}
  have aux {u v : G} (p : D.Walk u v) :
      ∀ᶠ x in cofinite, label (x * v) = label (x * u) := by
    induction p with
    | nil => exact Eventually.of_forall fun _ ↦ rfl
    | @cons u w v h _ ih =>
      have avoid (a : G) : ∀ᶠ x in cofinite, x * a ∉ (K : Set G) :=
        (mul_left_injective a).tendsto_cofinite.eventually K.finite_toSet.eventually_cofinite_notMem
      filter_upwards [ih, avoid u, avoid w] with x he hu hw
      rw [he]
      have ha : D.Adj (x * u) (x * w) := mulCayley_adj_mul_iff_right.mpr h
      ext C
      exact ⟨fun hc ↦ ComponentCompl.mem_of_adj _ _ hc hu ha.symm,
        fun hc ↦ ComponentCompl.mem_of_adj _ _ hc hw ha⟩
  obtain ⟨p⟩ := P.mulCayley_connected 1 g
  simpa only [mul_one] using aux p

theorem card_ends_of_infinite_intersections [Infinite (G ⧸ H)] (hfg : H.FG)
    (hi : ∀ g : G, Infinite ↥(H ⊓ MulAut.conj g • H)) :
    Nat.card (mulCayley (range P.val)).end = 1 := by
  have : Infinite G := Infinite.of_surjective _ (QuotientGroup.mk_surjective (s := H))
  apply card_ends_of_cofinite_component
  intro K
  let D := mulCayley (range P.val)
  let label (x : G) := {C : D.ComponentCompl K | x ∈ C}
  obtain ⟨L, hL⟩ := hfg.eventually_constant_of_infinite_intersections hi
    (f := label) (P.eventually_component_eq K)
  obtain ⟨x, hx, hK⟩ := (hL.and K.finite_toSet.eventually_cofinite_notMem).exists
  let C := D.componentComplMk hK
  have hc : C ∈ label x := D.componentComplMk_mem hK
  refine ⟨C, mem_cofinite.mp ?_⟩
  filter_upwards [hL] with y hy
  change C ∈ label y
  rwa [hy, ← hx]

theorem card_ends_of_commensurated [Infinite H] [Infinite (G ⧸ H)] (hfg : H.FG)
    (hc : Commensurable.commensurator H = ⊤) :
    Nat.card (mulCayley (range P.val)).end = 1 := by
  apply P.card_ends_of_infinite_intersections hfg
  intro g
  exact ((Commensurable.commensurator_mem_iff H g).mp (by rw [hc]; trivial)).infinite_inf

end Group.Generators

/-- On a connected locally finite graph, an infinite orbit with infinite finitely
generated stabiliser forces the acting group to have one end. -/
theorem SimpleGraph.InvariantUnder.one_end {V : Type*} [MulAction G V]
    {D : SimpleGraph V} [D.LocallyFinite] (ha : D.InvariantUnder G) (c : D.Connected)
    (x : V) [Infinite (MulAction.orbit G x)] [Infinite (MulAction.stabilizer G x)]
    (hfg : (MulAction.stabilizer G x).FG) (P : Group.Generators G ι) :
    Nat.card (mulCayley (range P.val)).end = 1 := by
  have := (MulAction.orbitEquivQuotientStabilizer G x).infinite_iff.mp inferInstance
  exact P.card_ends_of_commensurated hfg (ha.commensurator_stabilizer c x)
