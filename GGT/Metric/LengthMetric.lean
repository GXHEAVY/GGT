/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Geodesic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Almost shortest curves

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
uses geodesics in the cover. We work directly with lengths approaching the
distance. This gives quasi-geodesics with arbitrarily small positive error.
-/

@[expose] public section

namespace Metric

open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- For every positive error there is a continuous curve with a cumulative
length bound L. The increment on every subinterval bounds its endpoint distance. -/
def HasLengthMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (ε : ℝ), 0 < ε → ∃ (f : I → X) (L : I → ℝ),
    Continuous f ∧ f 0 = x ∧ f 1 = y ∧ L 1 - L 0 ≤ dist x y + ε ∧
    ∀ s t, s ≤ t → dist (f s) (f t) ≤ L t - L s

/-- The covering map preserves all pairwise distances locally. -/
def PreservesLocalDistances (p : X → Y) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, dist (p a) (p b) = dist a b

namespace HasLengthMetric

theorem nonexpanding (h : HasLengthMetric X) {p : X → Y} (hp : PreservesLocalDistances p)
    (x y : X) : dist (p x) (p y) ≤ dist x y := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f, L, hf, hx, hy, hl, hd⟩ := h x y ε hε
  choose U ho hu hi using hp
  have cover : univ ⊆ ⋃ z, f ⁻¹' U z := fun t _ ↦ mem_iUnion.mpr ⟨f t, hu _⟩
  obtain ⟨t, h₀, hm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun z ↦ (ho z).preimage hf) cover
  have aux (m : ℕ) : dist (p x) (p (f (t m))) ≤ L (t m) - L 0 := by
    induction m with
    | zero => simp [h₀, hx]
    | succ m ih =>
      obtain ⟨z, hz⟩ := ht m
      have hle := hm (Nat.le_succ m)
      have he := hi z _ (hz (left_mem_Icc.mpr hle)) _ (hz (right_mem_Icc.mpr hle))
      refine (dist_triangle _ (p (f (t m))) _).trans ?_
      rw [he]
      linarith only [ih, hd _ _ hle]
  specialize aux n
  rw [hn _ le_rfl, hy] at aux
  exact aux.trans hl

/-- Parametrise by distance from the starting point. A near minimiser need not
have monotone radial distance, but any two choices have the same error bound. -/
theorem quasiGeodesicSpace (h : HasLengthMetric X) {b : ℝ} (hb : 0 < b) :
    QuasiGeodesicSpace X 1 b := by
  refine ⟨zero_lt_one, hb.le, fun x y ↦ ?_⟩
  obtain ⟨f, L, hf, hx, hy, hl, hd⟩ := h x y b hb
  have hv := intermediate_value_univ (0 : I) 1
    (show Continuous fun t ↦ dist x (f t) from continuous_const.dist hf)
  rw [hx, hy, dist_self] at hv
  choose u hu using fun t : Icc (0 : ℝ) (dist x y) ↦ hv t.property
  let a (t : Icc (0 : ℝ) (dist x y)) : I := if t.val = dist x y then 1 else u t
  have ha (t) : dist x (f (a t)) = t.val := by
    unfold a
    split
    · next he => rw [hy, he]
    · exact hu t
  have upper (s t : I) (hst : s ≤ t) :
      dist (f s) (f t) ≤ |dist x (f s) - dist x (f t)| + b := by
    have hs := hd 0 s s.property.1
    have ht := hd t 1 t.property.2
    rw [hx] at hs
    rw [hy] at ht
    linarith only [hl, hs, ht, hd s t hst, dist_triangle x (f t) y,
      neg_le_abs (dist x (f s) - dist x (f t))]
  refine ⟨0, dist x y, dist_nonneg, f ∘ a, ?_, ?_, fun s t ↦ ?_⟩
  · exact (dist_eq_zero.mp (ha ⟨0, le_rfl, dist_nonneg⟩)).symm
  · simp [a, hy]
  rw [Subtype.dist_eq, Real.dist_eq, div_one, one_mul, Function.comp_apply,
    Function.comp_apply, ← ha s, ← ha t]
  constructor
  · rw [dist_comm x (f (a s)), dist_comm x (f (a t))]
    exact (sub_le_self _ hb.le).trans (abs_dist_sub_le _ _ _)
  rcases le_total (a s) (a t) with hst | hts
  · exact upper _ _ hst
  · rw [dist_comm (f (a s)), abs_sub_comm]
    exact upper _ _ hts

end HasLengthMetric

end Metric
