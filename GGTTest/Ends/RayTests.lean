/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.GraphPower
import GGT.Examples.StarBall
import GGT.Examples.CliqueSpeed
import GGT.Examples.Sublinear

/-!
# Selected shortcuts and full powers on two chains of cliques

**Sources.** Seward, [Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
and Krön and Möller, [Example 3.12](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=12).
-/

open SimpleGraph Filter SimpleGraph.WallDual

open PeriodicLine in
example (a : (line □ starGraph (0 : ℕ)).BallEnd (0, 0)) (b : line.BallEnd 0)
    (h : MapsBallEnd Prod.fst a b) : a.QuasiVisible ↔ b.QuasiVisible :=
  h.quasiVisible_iff (connected.boxProd (connected_starGraph 0)) connected
    (StarProduct.quasiIsometry_fst connected 0)

namespace CliqueChain

example : ∃ (R : ℕ) (E : SimpleGraph (Simplex.Vertex base)) (b : E.BallEnd root),
    0 < R ∧ graph ≤ E ∧ E ≤ graph.stepGraph R ∧ MapsBallEnd id direction b ∧ b.Visible :=
  by
    apply (BallEnd.quasiVisible_iff_shortcuts (Simplex.connected base)).mp
    refine (BallEnd.quasiVisible_iff (Simplex.connected base)).mpr ⟨level, embedding, fun k ↦ ?_⟩
    exact (eventually_ge_atTop k).mono fun _ hn ↦ reaches hn

example (R : ℕ) (hR : 0 < R) (b : (graph.stepGraph R).BallEnd root)
    (h : MapsBallEnd id direction b) : ¬ b.Visible := by
  intro hv
  have he := (h.visible_stepGraph_iff (Simplex.connected base) hR).mpr hv
  obtain ⟨p, _⟩ := (Boundary.exists_iff_visible (Simplex.walls base)
    (Simplex.median base) direction).mpr he
  exact empty_boundary.false p

end CliqueChain

namespace SlowChain

example (R : ℕ) (hR : 0 < R) (E : SimpleGraph Vertex) (lo : graph ≤ E)
    (hi : E ≤ graph.stepGraph R) (b : E.BallEnd root) (h : MapsBallEnd id direction b) :
    ¬ b.Visible := by
  intro hv
  have c := Simplex.connected base
  have he := (BallEnd.quasiVisible_iff_shortcuts c).mpr ⟨R, E, b, hR, lo, hi, h, hv⟩
  obtain ⟨r, hr, _⟩ := (BallEnd.quasiVisible_iff c).mp he
  exact no_embedding r hr

end SlowChain
