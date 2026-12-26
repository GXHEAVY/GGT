/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.SquareLoops
import GGT.Presentation.LocalPowers
import GGT.Tree.Hyperbolicity

/-!
# Where local geodesics work

**Source.** Touikan,
[Theorem 3.8.4 and Figure 3.8.5](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
motivate the comparison between trees and the axial grid. We also check the
obstruction to periodic local geodesics for elements of finite order.
-/

open SimpleGraph Metric

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) {n : ℕ} {f : ℕ → V}
    (hl : D.IsLocalGeodesic 2 n f) : D.IsQuasiGeodesic 2 n f :=
  t.connected.isQuasiGeodesic_of_local t.hasGromovProductBound (r := 1) (by norm_num) hl

example (k A : ℕ) : ∃ n f, AxialGrid.graph.IsLocalGeodesic k n f ∧
    ¬ AxialGrid.graph.IsQuasiGeodesic A n f := by
  obtain ⟨n, hn, f, hl, hc⟩ := AxialGrid.exists_closed k A
  refine ⟨n, f, hl, fun h ↦ hn.not_ge ?_⟩
  simpa [hc] using h.time n 0 le_rfl (Nat.zero_le n)

example {G ι : Type*} [Group G] (P : Group.Generators G ι)
    {δ : ℝ} (h : let := P.normedGroup; HasGromovProductBound G δ)
    {r : ℕ} (hr : 4 * δ < r) {w : List (ι × Bool)} (hw : w ≠ [])
    {m : ℕ} (hm : 0 < m) (he : P.wordProd w ^ m = 1) :
    ¬ P.HasLocalPowers (2 * r) w :=
  fun hl ↦ P.infinite_order_of_local h hr hl hw (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, he⟩)
