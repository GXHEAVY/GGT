/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.Honeycomb
public import GGT.Metric.DiamondDual

/-!
# The honeycomb as two layers of the cubic grid

**Sources.** Graf and Porta, [§3.1, Figure 2 and (7)](https://arxiv.org/pdf/1207.5989#page=6),
give the moves. Eppstein, [§2, Figure 1](https://arxiv.org/pdf/0807.2218#page=2),
gives the layers. Nica,
[Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
identifies the dual. We match the signs with the periodic cell convention.
-/

@[expose] public section

open SimpleGraph WallDual IntegerGrid

namespace Honeycomb

def coords (p : Site) : Fin 3 → ℤ :=
  ![-p.2.1, -p.2.2, p.2.1 + p.2.2 + if p.1 then 1 else 0]

theorem coords_translate (d : ℤ × ℤ) (p : Site) :
    coords (translate d p) = coords p + ![-d.1, -d.2, d.1 + d.2] := by
  funext i
  fin_cases i <;> simp [coords, translate] <;> ac_rfl

theorem coords_mem (p : Site) : coords p ∈ layers (Fin 3) := by
  rcases p with ⟨_ | _, i, j⟩ <;> simp [layers, Fin.sum_univ_three, coords] <;> omega

theorem coords_injective : Function.Injective coords := by
  rintro ⟨_ | _, i, j⟩ ⟨_ | _, k, l⟩ he <;>
    have h0 := congrFun he 0 <;> have h1 := congrFun he 1 <;> have h2 := congrFun he 2 <;>
    simp [coords] at h0 h1 h2 ⊢ <;> omega

theorem onto_layers (x : layers (Fin 3)) : ∃ p, coords p = x.val := by
  have hs := x.property
  simp only [layers, Set.mem_ofPred_eq, Fin.sum_univ_three] at hs
  rcases hs with hs | hs
  · refine ⟨(false, -x.val 0, -x.val 1), ?_⟩
    funext i
    fin_cases i <;> simp [coords]
    omega
  · refine ⟨(true, -x.val 0, -x.val 1), ?_⟩
    funext i
    fin_cases i <;> simp [coords]
    omega

theorem step_iff (p q : Site) : AxisStep (coords p) (coords q) ↔ net.graph.Adj p q := by
  rcases p with ⟨_ | _, i, j⟩ <;> rcases q with ⟨_ | _, k, l⟩ <;>
    simp [AxisStep, Fin.exists_fin_succ, Fin.forall_fin_succ, coords,
      PeriodicNet.graph, net, Prod.mk_sub_mk] <;> omega

noncomputable def layerIso : net.graph ≃g diamond (Fin 3) where
  toEquiv := Equiv.ofBijective (fun p ↦ (⟨coords p, coords_mem p⟩ : layers (Fin 3))) (by
    refine ⟨fun _ _ he ↦ coords_injective (congrArg Subtype.val he), fun x ↦ ?_⟩
    obtain ⟨p, hp⟩ := onto_layers x
    exact ⟨p, Subtype.ext hp⟩)
  map_rel_iff' := step_iff _ _

theorem axisSteps : net.graph.HasAxisSteps coords := by
  refine ⟨fun x y h ↦ (step_iff x y).mpr h, fun x y hn ↦ ?_⟩
  obtain ⟨z, a, hz⟩ := (diamond_steps (Fin 3)).closer (layerIso.injective.ne hn)
  obtain ⟨p, rfl⟩ := layerIso.surjective z
  exact ⟨p, layerIso.map_rel_iff.mp a, hz⟩

theorem dist (p q : Site) : net.graph.dist p q = taxi (coords p) (coords q) :=
  axisSteps.dist p q

theorem pairs : RealizesPairs axisWalls coords := by
  intro x i j
  obtain ⟨v, hv⟩ := realizesPairs (ι := Fin 3) (by decide) x i j
  obtain ⟨p, hp⟩ := onto_layers v
  exact ⟨p, by rw [hp]; exact hv⟩

noncomputable def dualIso (o : Site) :
    WallDual.graph (axisWalls ∘ coords) o ≃g IntegerGrid.graph (Fin 3) :=
  pairs.completion (steps _).isWallMap (IntegerGrid.isMedianGraph _) o

theorem dualIso_principal (o p : Site) :
    dualIso o (principal axisSteps.isWallMap axisSteps.connected o p) = coords p :=
  pairs.completion_principal (steps _).isWallMap (IntegerGrid.isMedianGraph _)
    axisSteps.isWallMap axisSteps.connected o p

end Honeycomb
