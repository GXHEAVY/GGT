/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite distance between maps

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.1.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=98).
We prove the stability and composition rules also for pseudometrics.
The domain of a pair of maps at finite distance needs no metric.
-/

@[expose] public section

namespace Metric

open NNReal

variable {W X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The distance between corresponding outputs has a uniform finite upper bound. -/
def FiniteDistance (f g : X → Y) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ x, dist (f x) (g x) ≤ r

namespace FiniteDistance

variable {f g h : X → Y}

@[refl] theorem refl (f : X → Y) : FiniteDistance f f :=
  ⟨0, le_rfl, by simp⟩

@[symm] theorem symm (hfg : FiniteDistance f g) : FiniteDistance g f := by
  obtain ⟨r, hr, h⟩ := hfg
  exact ⟨r, hr, fun x ↦ (dist_comm _ _).trans_le (h x)⟩

theorem trans (hfg : FiniteDistance f g) (hgh : FiniteDistance g h) :
    FiniteDistance f h := by
  obtain ⟨r, hr, u⟩ := hfg
  obtain ⟨s, hs, v⟩ := hgh
  exact ⟨r + s, add_nonneg hr hs, fun x ↦
    (dist_triangle _ (g x) _).trans (add_le_add (u x) (v x))⟩

theorem precomp (hfg : FiniteDistance f g) (u : W → X) :
    FiniteDistance (f ∘ u) (g ∘ u) := by
  obtain ⟨r, hr, h⟩ := hfg
  exact ⟨r, hr, fun w ↦ h (u w)⟩

theorem postcomp (hfg : FiniteDistance f g) {u : Y → Z} (hu : QuasiIsometricEmbedding u) :
    FiniteDistance (u ∘ f) (u ∘ g) := by
  obtain ⟨r, hr, h⟩ := hfg
  obtain ⟨A, B, ha, hb, hd⟩ := hu
  have ha' := zero_le_one.trans ha
  exact ⟨A * r + B, by positivity, fun x ↦
    (hd _ _).1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h x) ha') _)⟩

end FiniteDistance

variable [PseudoMetricSpace X] {f : X → Y}

/-- Moving every image point a bounded distance preserves quasi-isometric embeddings. -/
theorem QuasiIsometricEmbedding.of_dist_le (hf : QuasiIsometricEmbedding f)
    {g : X → Y} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, dist (f x) (g x) ≤ r) :
    QuasiIsometricEmbedding g := by
  obtain ⟨A, B, ha, hb, hd⟩ := hf
  have ha' := zero_le_one.trans ha
  refine ⟨A, B + (r + r) + A * (r + r), ha, by positivity, fun x y ↦ ?_⟩
  have hxy := add_le_add (h x) (h y)
  constructor
  · refine (dist_triangle4_left (f x) (f y) _ _).trans ?_
    linarith only [hxy, (hd x y).1, mul_nonneg ha' (add_nonneg hr hr)]
  · have hfg := (dist_triangle4_right (f x) (f y) (g x) (g y)).trans
      (add_le_add_left hxy _)
    linarith only [(hd x y).2, mul_le_mul_of_nonneg_left hfg ha', hr]

theorem QuasiIsometricEmbedding.of_finiteDistance (hf : QuasiIsometricEmbedding f)
    {g : X → Y} (h : FiniteDistance f g) : QuasiIsometricEmbedding g := by
  obtain ⟨_, hr, hd⟩ := h
  exact hf.of_dist_le hr hd

theorem QuasiIsometry.of_finiteDistance (hf : QuasiIsometry f) {g : X → Y}
    (h : FiniteDistance f g) : QuasiIsometry g := by
  obtain ⟨r, hr, hd⟩ := hf.2
  refine ⟨hf.1.of_finiteDistance h, ?_⟩
  obtain ⟨s, hs, hu⟩ := h.symm
  refine ⟨s + r, add_nonneg hs hr, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hd y
  exact ⟨x, (dist_triangle _ (f x) _).trans (add_le_add (hu x) hx)⟩

/-- Two multiplicative estimates, with no additive error. For an equivalence,
apply this predicate to its forward map. -/
def Bilipschitz (f : X → Y) : Prop :=
  ∃ K L : ℝ≥0, LipschitzWith K f ∧ AntilipschitzWith L f

theorem Bilipschitz.comp {g : Y → Z} (hg : Bilipschitz g) (hf : Bilipschitz f) :
    Bilipschitz (g ∘ f) := by
  obtain ⟨_, _, hg, hg'⟩ := hg
  obtain ⟨_, _, hf, hf'⟩ := hf
  exact ⟨_, _, hg.comp hf, hg'.comp hf'⟩

theorem Bilipschitz.trans {e : X ≃ Y} {u : Y ≃ Z} (he : Bilipschitz e) (hu : Bilipschitz u) :
    Bilipschitz (e.trans u) :=
  hu.comp he

end Metric
