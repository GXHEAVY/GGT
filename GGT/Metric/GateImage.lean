/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Halfspace

/-!
# Gate images and halfspace boundaries

**Source.** Dress and Scharlau, *Gated sets in metric spaces*,
[§2, Theorem (a) and proof of (c), pp. 116–117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=125).
We specialise to connected graphs and make the first projection onto the
target explicit for ambient inputs. For halfspaces see Cashen,
[Definition 1.3.43 and Lemma 1.3.44](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=192).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {s t : Set V} {x y a b z : V}

/-- The image of t under projection onto s, with the target written first. -/
def gateImage (D : SimpleGraph V) (s t : Set V) : Set V :=
  {a | ∃ y ∈ t, D.IsGate s y a}

/-- A gate in the image is recovered by projecting back. -/
theorem IsGate.return_gate (h : D.IsGate s y a) (c : D.Connected)
    (hy : y ∈ t) (k : D.IsGate t a b) : D.IsGate s b a := by
  apply h.of_mem_interval c
  rw [vertexInterval_comm]
  exact k.2 y hy

/-- Project first into s, then into t and finally back into s. -/
theorem IsGate.gateImage (ha : D.IsGate s x a) (c : D.Connected)
    (ht : ∀ u, ∃ v, D.IsGate t u v) (hb : D.IsGate t a b) (hz : D.IsGate s b z) :
    D.IsGate (D.gateImage s t) x z := by
  refine ⟨⟨b, hb.1, hz⟩, ?_⟩
  rintro w ⟨y, hy, hw⟩
  obtain ⟨v, hv⟩ := ht w
  have kw := hw.return_gate c hy hv
  have h₁ := hb.dist_add c hv.1
  have h₂ := hz.dist_add c ha.1
  have h₃ := kw.dist_add c ha.1
  have h₄ := kw.dist_add c hz.1
  have h₅ := c.dist_triangle (u := z) (v := b) (w := v)
  rw [dist_comm (u := b) (v := z), dist_comm (u := z) (v := a),
    dist_comm (u := b) (v := a)] at h₂
  rw [dist_comm (u := w) (v := a), dist_comm (u := v) (v := a)] at h₃
  rw [dist_comm (u := w) (v := z), dist_comm (u := v) (v := z)] at h₄
  have := c.dist_triangle (u := a) (v := z) (w := w)
  have := ha.dist_add c hz.1
  have := ha.dist_add c hw.1
  exact c.mem_vertexInterval.mpr (by omega)

theorem Connected.gateImage_gated (c : D.Connected)
    (hs : ∀ u, ∃ v, D.IsGate s u v) (ht : ∀ u, ∃ v, D.IsGate t u v) (x : V) :
    ∃ z, D.IsGate (D.gateImage s t) x z := by
  obtain ⟨a, ha⟩ := hs x
  obtain ⟨b, hb⟩ := ht a
  obtain ⟨z, hz⟩ := hs b
  exact ⟨z, ha.gateImage c ht hb hz⟩

/-- Vertices inside s with an edge to the other side. -/
def innerBoundary (D : SimpleGraph V) (s : Set V) : Set V :=
  {a | a ∈ s ∧ ∃ y ∉ s, D.Adj a y}

theorem IsGate.mem_innerBoundary (h : D.IsGate s x a) (c : D.Connected) (hx : x ∉ s) :
    a ∈ D.innerBoundary s := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist a x
  cases p with
  | nil => exact (hx h.1).elim
  | @cons _ b _ e p =>
    refine ⟨h.1, b, ?_, e⟩
    intro hb
    have hle := h.nearest c b hb
    rw [dist_comm (u := x) (v := a), dist_comm (u := x) (v := b)] at hle
    rw [Walk.length_cons] at hp
    have := SimpleGraph.dist_le p
    omega

theorem Connected.innerBoundary_eq_gateImage (c : D.Connected)
    (hs : ∀ u, ∃ v, D.IsGate s u v) : D.innerBoundary s = D.gateImage s sᶜ := by
  ext a
  constructor
  · rintro ⟨ha, x, hx, e⟩
    obtain ⟨z, hz⟩ := hs x
    have hne : D.dist x z ≠ 0 := fun h ↦ hx ((c.dist_eq_zero_iff.mp h).symm ▸ hz.1)
    have he : z = a := hz.eq_of_nearest c ha (by rw [dist_eq_one_iff_adj.mpr e.symm]; omega)
    exact ⟨x, hx, he ▸ hz⟩
  · rintro ⟨x, hx, h⟩
    exact h.mem_innerBoundary c hx

/-- The assertion includes empty and full sides. A single boundary vertex
witnesses nonemptiness of both sets when the convexity test needs it. -/
theorem IsHalfspace.innerBoundary_convex (h : D.IsHalfspace s) (g : D.IsMedianGraph) :
    D.IsIntervalConvex (D.innerBoundary s) := by
  intro a ha
  obtain ⟨x, hx, _⟩ := ha.2
  have hs := fun u ↦ (g.existsUnique_gate ⟨a, ha.1⟩ h.1 u).exists
  have ht := fun u ↦ (g.existsUnique_gate ⟨x, hx⟩ h.2 u).exists
  rw [g.connected.innerBoundary_eq_gateImage hs] at ha ⊢
  exact g.connected.convex_of_gates (g.connected.gateImage_gated hs ht) a ha

end SimpleGraph
