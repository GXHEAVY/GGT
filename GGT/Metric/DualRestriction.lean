/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DualGates

/-!
# Restricting wall coordinates without losing pairs

**Source.** Nica, [§4, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7),
defines the dual component by consistency and finite change.
[Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12)
uses independence of three directions. We isolate the needed
condition on pairs of coordinates.
-/

@[expose] public section

namespace SimpleGraph.WallDual

variable {V X ι : Type*} {W : X → Set ι} {f : V → X} {D : SimpleGraph X}

/-- On any two labels, every row can be matched in the restricted family. -/
def RealizesPairs (W : X → Set ι) (f : V → X) : Prop :=
  ∀ x i j, ∃ v, (i ∈ W (f v) ↔ i ∈ W x) ∧ (j ∈ W (f v) ↔ j ∈ W x)

theorem RealizesPairs.consistent_iff (hp : RealizesPairs W f) (s : Set ι) :
    Consistent (W ∘ f) s ↔ Consistent W s := by
  constructor
  · intro h i j
    obtain ⟨v, hi, hj⟩ := h i j
    exact ⟨f v, hi, hj⟩
  · intro h i j
    obtain ⟨x, hi, hj⟩ := h i j
    obtain ⟨v, ha, hb⟩ := hp x i j
    exact ⟨v, ha.trans hi, hb.trans hj⟩

theorem realizesPairs_iff :
    RealizesPairs W f ↔ ∀ s, Consistent (W ∘ f) s ↔ Consistent W s := by
  refine ⟨fun hp ↦ hp.consistent_iff, fun h x i j ↦ ?_⟩
  have hx : Consistent W (W x) := fun _ _ ↦ ⟨x, Iff.rfl, Iff.rfl⟩
  exact (h (W x)).mpr hx i j

def RealizesPairs.iso (hp : RealizesPairs W f) (o : V) :
    graph (W ∘ f) o ≃g graph W (f o) where
  toFun a := ⟨a.val, (hp.consistent_iff _).mp a.property.1, a.property.2⟩
  invFun b := ⟨b.val, (hp.consistent_iff _).mpr b.property.1, b.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

noncomputable def RealizesPairs.completion (hp : RealizesPairs W f)
    (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) : graph (W ∘ f) o ≃g D :=
  (hp.iso o).trans (principalIso h g (f o)).symm

theorem RealizesPairs.completion_principal (hp : RealizesPairs W f)
    (h : D.IsWallMap W) (g : D.IsMedianGraph) {G : SimpleGraph V}
    (k : G.IsWallMap (W ∘ f)) (c : G.Connected) (o v : V) :
    hp.completion h g o (principal k c o v) = f v := by
  change (principalIso h g (f o)).symm (principalIso h g (f o) (f v)) = _
  exact (principalIso h g (f o)).symm_apply_apply _

end SimpleGraph.WallDual
