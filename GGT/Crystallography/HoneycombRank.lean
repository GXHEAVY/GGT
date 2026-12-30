/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Metric.GridRank
public import GGT.Crystallography.HoneycombDual
public import GGT.Metric.DualRelabel

/-!
# No quasi-isometry between the honeycomb and its wall dual

**Sources.** Nica, [Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
identifies the cubic grid. We apply Löh,
[Proposition 5.2.4(1)](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
and
[Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141),
and transport the rank obstruction to every exact wall representation.
-/

public section

open SimpleGraph WallDual IntegerGrid

namespace Honeycomb

variable {ι : Type*} {W : Site → Set ι}

theorem no_dual_embedding (h : net.graph.IsWallMap W) (o : Site) :
    let := (WallDual.connected h axisSteps.connected o).vertexMetric.toPseudoMetricSpace
    let := axisSteps.connected.vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : Vertex W o → Site, Metric.QuasiIsometricEmbedding f := by
  intro _ _
  rintro ⟨f, hf⟩
  let e : IntegerGrid.graph (Fin 3) ≃g WallDual.graph W o :=
    (dualIso o).symm.trans (changeIso axisSteps.isWallMap h axisSteps.connected o o)
  let := (steps (Fin 3)).connected.vertexMetric.toPseudoMetricSpace
  let := (diamond_steps (Fin 3)).connected.vertexMetric.toPseudoMetricSpace
  have he := e.vertex_quasiIsometry (steps _).connected (WallDual.connected h axisSteps.connected o)
  have hl := layerIso.vertex_quasiIsometry axisSteps.connected (diamond_steps _).connected
  exact no_embedding 2 ⟨_, hl.1.comp (hf.comp he.1)⟩

theorem no_quasiIsometry_to_dual (h : net.graph.IsWallMap W) (o : Site) :
    let := axisSteps.connected.vertexMetric.toPseudoMetricSpace
    let := (WallDual.connected h axisSteps.connected o).vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : Site → Vertex W o, Metric.QuasiIsometry f := by
  intro _ _
  rintro ⟨f, hf⟩
  obtain ⟨u, hu, _⟩ := hf.exists_quasiInverse
  exact no_dual_embedding h o ⟨u, hu.1⟩

end Honeycomb
