/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FiniteDistance
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Rips complexes and coarse maps

**Sources.** Druţu and Kapovich,
[§9.2.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=317),
[Lemma 9.28](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
and the face estimate in
[Proposition 9.32](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=319).
Chazal, de Silva and Oudot,
[proof of Proposition 3.3](https://arxiv.org/pdf/1207.3885#page=5) and
[§4.2.1](https://arxiv.org/pdf/1207.3885#page=7), use unions of images to test contiguity.
We work with nonnegative scales and pseudometrics. The conclusions concern
abstract simplices only.
-/

@[expose] public section

open NNReal

namespace Metric

/-- The nonempty finite sets of pairwise distance at most the scale. -/
def ripsComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ≥0) : AbstractSimplicialComplex X where
  faces := {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (r : ℝ)}
  isRelLowerSet_faces := fun _ h ↦
    ⟨h.1, fun _ hsub hn ↦ ⟨hn, fun x hx y hy ↦ h.2 x (hsub hx) y (hsub hy)⟩⟩
  singleton_mem x := by
    exact ⟨Finset.singleton_nonempty _, by simp⟩

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem mem_ripsComplex {s : Finset X} {r : ℝ≥0} :
    s ∈ ripsComplex X r ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (r : ℝ) := Iff.rfl

theorem monotone_ripsComplex (X : Type*) [PseudoMetricSpace X] :
    Monotone (ripsComplex X) := by
  intro r t h s hs
  exact ⟨hs.1, fun x hx y hy ↦ (hs.2 x hx y hy).trans h⟩

/-- Finite distance means each pair of corresponding outputs lies in a common
face at one uniform scale. Equal outputs give a singleton. -/
theorem finiteDistance_iff_ripsComplex {Z : Type*} [DecidableEq Y] {f g : Z → Y} :
    FiniteDistance f g ↔ ∃ c : ℝ≥0, ∀ x, ({f x, g x} : Finset Y) ∈ ripsComplex Y c := by
  constructor
  · rintro ⟨c, hc, h⟩
    let t : ℝ≥0 := ⟨c, hc⟩
    refine ⟨t, fun x ↦ ?_⟩
    suffices nnDist (f x) (g x) ≤ t ∧ nnDist (g x) (f x) ≤ t by
      simpa [mem_ripsComplex] using this
    exact ⟨h x, (dist_comm (g x) (f x)).trans_le (h x)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, c.coe_nonneg, fun x ↦ (mem_ripsComplex.mp (hc x)).2 _ (by simp) _ (by simp)⟩

variable [DecidableEq Y] {f g : X → Y} {r t : ℝ≥0}

/-- A coarse Lipschitz bound controls all image faces, including those of lower dimension. -/
theorem ripsComplex_map_le {L A : ℝ≥0} (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y + A)
    (r : ℝ≥0) :
    (ripsComplex X r).toPreAbstractSimplicialComplex.map f ≤
      (ripsComplex Y (L * r + A)).toPreAbstractSimplicialComplex := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hs.1.image f, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (hf x y).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hs.2 x hx y hy) L.coe_nonneg) _)

/-- If both maps send each face into a face at scale t and the maps are c-close,
the union of the images is a face at scale t + c. -/
theorem ripsComplex_union_image {c : ℝ≥0}
    (hf : (ripsComplex X r).toPreAbstractSimplicialComplex.map f ≤
      (ripsComplex Y t).toPreAbstractSimplicialComplex)
    (hg : (ripsComplex X r).toPreAbstractSimplicialComplex.map g ≤
      (ripsComplex Y t).toPreAbstractSimplicialComplex)
    (h : ∀ x, dist (f x) (g x) ≤ c) {s : Finset X} (hs : s ∈ ripsComplex X r) :
    s.image f ∪ s.image g ∈ ripsComplex Y (t + c) := by
  have F : s.image f ∈ ripsComplex Y t := hf ⟨s, hs, rfl⟩
  have G : s.image g ∈ ripsComplex Y t := hg ⟨s, hs, rfl⟩
  have cross (a b : Y) (ha : a ∈ s.image f) (hb : b ∈ s.image g) :
      dist a b ≤ (t : ℝ) + c := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact (dist_triangle _ (f x) _).trans
      (add_le_add (F.2 a ha _ (Finset.mem_image_of_mem _ hx)) (h x))
  refine ⟨F.1.mono Finset.subset_union_left, fun a ha b hb ↦ ?_⟩
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact (F.2 a ha b hb).trans (le_add_of_nonneg_right c.coe_nonneg)
  · exact cross a b ha hb
  · exact (dist_comm a b).trans_le (cross b a hb ha)
  · exact (G.2 a ha b hb).trans (le_add_of_nonneg_right c.coe_nonneg)

/-- A map moving each point at most c can enlarge a face by twice c. -/
theorem ripsComplex_union_self [DecidableEq X] {u : X → X} {c : ℝ≥0}
    (hu : ∀ x, dist (u x) x ≤ c) {s : Finset X} (hs : s ∈ ripsComplex X r) :
    s ∪ s.image u ∈ ripsComplex X (r + c + c) := by
  have near (x : X) (hx : x ∈ s ∪ s.image u) : ∃ a ∈ s, dist x a ≤ c := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨x, h, by simp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact ⟨a, ha, hu a⟩
  refine ⟨hs.1.mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := near x hx
  obtain ⟨b, hb, hyb⟩ := near y hy
  rw [NNReal.coe_add, NNReal.coe_add]
  linarith [hs.2 a ha b hb, dist_triangle x a b, dist_triangle x b y, dist_comm y b]

/-- One enlargement works for the two round trips at every scale. -/
theorem QuasiInverse.ripsComplex [DecidableEq X] {u : Y → X} (h : QuasiInverse f u) :
    ∃ c : ℝ≥0, ∀ r : ℝ≥0,
      (∀ s ∈ Metric.ripsComplex X r, s ∪ s.image (u ∘ f) ∈ Metric.ripsComplex X (r + c + c)) ∧
      (∀ s ∈ Metric.ripsComplex Y r, s ∪ s.image (f ∘ u) ∈ Metric.ripsComplex Y (r + c + c)) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨⟨max R 0, le_max_right _ _⟩, fun r ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · exact ripsComplex_union_self (fun x ↦ (hR x (f x)).1.trans (le_max_left _ _)) hs
  · exact ripsComplex_union_self (fun y ↦ (hR (u y) y).2.trans (le_max_left _ _)) hs

end Metric
