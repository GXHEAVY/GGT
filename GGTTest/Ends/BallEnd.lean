/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.StarBall

/-!
# Tests on vertex ends and components outside balls

**Sources.** Compare Krön, [Example 5](https://arxiv.org/pdf/math/0010033#page=12),
and Bürger and Kurkofka,
[Part I, Lemma 2.6](https://arxiv.org/pdf/2004.00594#page=6).
-/

open SimpleGraph PeriodicLine StarProduct

example {V U : Type*} {D : SimpleGraph V} [D.LocallyFinite]
    (c : D.Connected) (a : V) (o : U) :
    Nonempty ((D □ starGraph o).BallEnd (a, o) ≃ D.end) :=
  star_equiv c a o

example (a : ℤ) : Function.Bijective (BallEnd.toEnd : line.BallEnd a → line.end) :=
  BallEnd.bijective_toEnd connected a

example : ¬ Function.Injective
    (BallEnd.toEnd : (line □ starGraph (0 : ℕ)).BallEnd (0, 0) → _) :=
  star_not_injective 0 0

example : ¬ Function.Surjective
    (BallEnd.toEnd : (⊤ : SimpleGraph ℕ).BallEnd 0 → _) :=
  complete_not_surjective 0

example (b : (line □ starGraph (0 : ℕ)).BallEnd (0, 0)) :
    MapsBallEnd (sliceGate 0) b b ∧ ¬ MapsEnd (sliceGate 0) b.toEnd b.toEnd :=
  ⟨star_slice _ _ _, connected.not_mapsEnd_fst (connected_starGraph 0) _
    (fun x ↦ (x, 0)) _⟩

example (e : ((line □ line) □ starGraph (0 : ℕ)).end) :
    (∃! b : ((line □ line) □ starGraph (0 : ℕ)).BallEnd ((0, 0), 0), b.toEnd = e) ∧
      ¬ EscapesBalls ((0, 0), 0) e := by
  obtain ⟨hd, hu⟩ := grid_star_unique 0 e
  exact ⟨hu, fun he ↦
    ((connected.boxProd connected).boxProd (connected_starGraph 0)
      |>.escapesBalls_iff_undominated _ _).mp he _ hd⟩

example {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}
    (h : D.IsWallMap W) (g : D.IsMedianGraph) (e : D.end) :
    (∀ u : V → V, (∀ x, D.dist (u x) x ≤ 1) → MapsEnd u e e) ↔
      ∀ s, ApproachesEnd s e →
        ∃ b : WallDual.Boundary W, b.toEnd h g = e ∧ b.Adherent s :=
  (g.connected.undominated_iff_one e).symm.trans (WallDual.Boundary.undominated_iff h g e)
