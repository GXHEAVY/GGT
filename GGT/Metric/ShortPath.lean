/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Geodesic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Joining segments without losing the distance bound

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.3.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=110)
leaves the geodesic assertion as a check. We use paths of speed at most one.
If the travel time equals the distance then the path is isometric on that interval.
-/

@[expose] public section

namespace Metric

open Set

variable {X : Type*} [PseudoMetricSpace X] {x y z : X} {a b : ℝ}

/-- A path defined on the whole line, with prescribed endpoints at times zero and a. -/
def ShortPath (x y : X) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : ℝ → X, f 0 = x ∧ f a = y ∧ ∀ s t, dist (f s) (f t) ≤ |s - t|

namespace ShortPath

theorem refl (x : X) : ShortPath x x 0 :=
  ⟨le_rfl, fun _ ↦ x, rfl, rfl, fun s t ↦ by rw [dist_self]; exact abs_nonneg _⟩

theorem symm (h : ShortPath x y a) : ShortPath y x a := by
  obtain ⟨ha, f, hx, hy, hf⟩ := h
  refine ⟨ha, fun t ↦ f (a - t), by simpa, by simpa, fun s t ↦ ?_⟩
  refine (hf _ _).trans_eq ?_
  rw [show a - s - (a - t) = t - s by linarith, abs_sub_comm]

theorem trans (h : ShortPath x y a) (k : ShortPath y z b) : ShortPath x z (a + b) := by
  obtain ⟨ha, f, hx, hy, hf⟩ := h
  obtain ⟨hb, g, hy', hz, hg⟩ := k
  let u (t : ℝ) := if t ≤ a then f t else g (t - a)
  have left (t) (ht : t ≤ a) : u t = f t := ite_eq_left ht
  have right (t) (ht : a ≤ t) : u t = g (t - a) := by
    rcases ht.eq_or_lt with rfl | hlt
    · rw [left _ le_rfl, sub_self, hy, hy']
    · exact ite_eq_right hlt.not_ge
  have cross (s t) (hs : s ≤ a) (ht : a ≤ t) : dist (u s) (u t) ≤ |s - t| := by
    rw [left _ hs, right _ ht, abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
    have h₁ := hf s a
    have h₂ := hg 0 (t - a)
    rw [hy, abs_of_nonpos (sub_nonpos.mpr hs)] at h₁
    rw [hy', abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mpr ht))] at h₂
    linarith [dist_triangle (f s) y (g (t - a))]
  refine ⟨add_nonneg ha hb, u, (left _ ha).trans hx, ?_, fun s t ↦ ?_⟩
  · rw [right _ (le_add_of_nonneg_right hb), add_sub_cancel_left, hz]
  rcases le_total s a with hs | hs <;> rcases le_total t a with ht | ht
  · rw [left _ hs, left _ ht]; exact hf _ _
  · exact cross _ _ hs ht
  · rw [dist_comm, abs_sub_comm]; exact cross _ _ ht hs
  · rw [right _ hs, right _ ht]
    exact (hg _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem interval {L : ℝ} {f : Icc (0 : ℝ) L → X} (h : Isometry f)
    (s t : Icc (0 : ℝ) L) : ShortPath (f s) (f t) |s.val - t.val| := by
  have hL : 0 ≤ L := s.property.1.trans s.property.2
  have aux (u v : Icc (0 : ℝ) L) (hu : u.val ≤ v.val) :
      ShortPath (f u) (f v) |u.val - v.val| := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
    refine ⟨sub_nonneg.mpr hu, fun r ↦ f (projIcc 0 L hL (u.val + r)), ?_, ?_, fun r w ↦ ?_⟩
    · simp
    · simp
    rw [h.dist_eq]
    simpa [Real.dist_eq] using
      (LipschitzWith.projIcc hL).dist_le_mul (u.val + r) (u.val + w)
  rcases le_total s.val t.val with hst | hts
  · exact aux s t hst
  · rw [abs_sub_comm]; exact (aux t s hts).symm

theorem geodesic (h : ShortPath x y (dist x y)) :
    ∃ (L : ℝ) (hL : 0 ≤ L) (γ : Icc (0 : ℝ) L → X), GeodesicBetween x y hL γ := by
  obtain ⟨hL, f, hx, hy, hf⟩ := h
  refine ⟨_, hL, fun t ↦ f t.val, Isometry.of_dist_eq ?_, hx, hy⟩
  intro s t
  rw [Subtype.dist_eq, Real.dist_eq]
  refine le_antisymm (hf _ _) ?_
  have lower (u v : Icc (0 : ℝ) (dist x y)) :
      v.val - u.val ≤ dist (f u.val) (f v.val) := by
    have hu := hf 0 u.val
    have hv := hf v.val (dist x y)
    rw [hx, abs_of_nonpos (sub_nonpos.mpr u.property.1)] at hu
    rw [hy, abs_of_nonpos (sub_nonpos.mpr v.property.2)] at hv
    linarith only [hu, hv, dist_triangle x (f u.val) y,
      dist_triangle (f u.val) (f v.val) y]
  rw [abs_le]
  constructor
  · linarith only [lower s t]
  · exact (lower t s).trans_eq (dist_comm _ _)

end ShortPath

end Metric
