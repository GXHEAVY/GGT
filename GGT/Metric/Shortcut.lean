/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.ThinTriangles
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Shortcuts in closed chains

**Source.** Löh, *Geometric Group Theory*,
[Lemma 6.4.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178).
We use integer parameters and a direct product comparison at a farthest
vertex. The sequence may repeat vertices or have stationary steps.
-/

public section

namespace Metric.HasGromovProductBound

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {r n : ℕ}

/-- If neither neighbour is farther from o than p is, and both are at
distance r from p, they cannot be 2r apart once r exceeds twice the error. -/
theorem shortcut_at_max (h : HasGromovProductBound X δ) {o p x y : X} {s : ℝ}
    (hs : 2 * δ < s) (hx : dist p x = s) (hy : dist p y = s)
    (hxo : dist o x ≤ dist o p) (hyo : dist o y ≤ dist o p) : dist x y < 2 * s := by
  have he := hasGromovProductBound_iff_four_point.mp h o x p y
  rw [← sub_le_iff_le_add, le_max_iff] at he
  rcases he with he | he <;> linarith [dist_comm y p, dist_comm x p]

/-- A nonempty closed chain with steps of length at most one has a strictly shorter connection
between two of its vertices at most 2r time steps apart. -/
theorem exists_shortcut (h : HasGromovProductBound X δ) (hr : 2 * δ < r) (f : ℕ → X)
    (hn : 0 < n) (hc : f n = f 0)
    (hd : ∀ i j : ℕ, i ≤ j → j ≤ n → dist (f i) (f j) ≤ (↑(j - i) : ℝ)) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ j - i ≤ 2 * r ∧ dist (f i) (f j) < (↑(j - i) : ℝ) := by
  have hr' : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r by linarith [h.nonneg (f 0)])
  by_cases hs : n ≤ 2 * r
  · exact ⟨0, n, hn, le_rfl, by omega, by simp [hc, hn]⟩
  by_contra! hno
  obtain ⟨m, hm, hmax⟩ := (Finset.range (n + 1)).exists_max_image
    (fun i ↦ dist (f 0) (f i)) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm hmax
  have he (i j : ℕ) (hij : i < j) (hj : j ≤ n) (hk : j - i ≤ 2 * r) :
      dist (f i) (f j) = (↑(j - i) : ℝ) :=
    le_antisymm (hd i j hij.le hj) (hno i j hij hj hk)
  have hl : (r : ℝ) ≤ dist (f 0) (f m) := by
    simpa only [Nat.sub_zero] using (he 0 r hr' (by omega) (by omega)).symm.le.trans
      (hmax r (by omega))
  have hm₁ : r ≤ m := by
    simpa using hl.trans (hd 0 m (by omega) hm)
  have hm₂ : r ≤ n - m := by
    have hu := hd m n hm le_rfl
    rw [hc, dist_comm] at hu
    exact_mod_cast hl.trans hu
  have hx := he (m - r) m (by omega) hm (by omega)
  have hy := he m (m + r) (by omega) (by omega) (by omega)
  rw [dist_comm, show m - (m - r) = r by omega] at hx
  rw [show m + r - m = r by omega] at hy
  have hb := h.shortcut_at_max hr hx hy (hmax _ (by omega)) (hmax _ (by omega))
  rw [he (m - r) (m + r) (by omega) (by omega) (by omega),
    show m + r - (m - r) = 2 * r by omega] at hb
  norm_num at hb

end Metric.HasGromovProductBound
