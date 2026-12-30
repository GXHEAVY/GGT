/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Hyperbolicity

/-!
# Containment in a bounded neighbourhood

**Sources.** Bowditch, [§15, p. 69](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70),
uses coarse containment and intersection. Abbott and Martínez-Pedroza,
[§2, pp. 7–8](https://arxiv.org/pdf/2404.16628#page=7),
match subsets at finite Hausdorff distance. We separate the
two directions and work with integer bounds on graph vertices.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {S T U : Set V} {f : V → W}

/-- Every vertex of S is within a fixed distance of some vertex of T. -/
def CoarselyContained (D : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ R : ℕ, ∀ x ∈ S, ∃ y ∈ T, D.dist x y ≤ R

/-- Finite Hausdorff distance in a connected graph, with a bound in each direction. -/
def CoarselyEqual (D : SimpleGraph V) (S T : Set V) : Prop :=
  D.CoarselyContained S T ∧ D.CoarselyContained T S

theorem CoarselyContained.of_subset (h : S ⊆ T) : D.CoarselyContained S T :=
  ⟨0, fun x hx ↦ ⟨x, h hx, dist_self.le⟩⟩

theorem CoarselyContained.trans (h : D.CoarselyContained S T)
    (g : D.CoarselyContained T U) (c : D.Connected) : D.CoarselyContained S U := by
  obtain ⟨R, hr⟩ := h
  obtain ⟨K, hk⟩ := g
  refine ⟨R + K, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hr x hx
  obtain ⟨z, hz, hyz⟩ := hk y hy
  exact ⟨z, hz, c.dist_triangle.trans (Nat.add_le_add hxy hyz)⟩

theorem CoarselyContained.infinite [D.LocallyFinite] (h : D.CoarselyContained S T)
    (c : D.Connected) (hi : S.Infinite) : T.Infinite := by
  obtain ⟨R, hr⟩ := h
  intro ht
  refine hi ((ht.biUnion (fun y _ ↦ c.finite_closedBall y R)).subset ?_)
  intro x hx
  obtain ⟨y, hy, he⟩ := hr x hx
  exact mem_iUnion₂.mpr ⟨y, hy, he⟩

theorem CoarselyEqual.symm (h : D.CoarselyEqual S T) : D.CoarselyEqual T S := ⟨h.2, h.1⟩

theorem CoarselyEqual.trans (h : D.CoarselyEqual S T) (g : D.CoarselyEqual T U)
    (c : D.Connected) : D.CoarselyEqual S U := ⟨h.1.trans g.1 c, g.2.trans h.2 c⟩

theorem Connected.coarselyContained_image_iff (c : D.Connected) (d : E.Connected)
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    E.CoarselyContained (f '' S) (f '' T) ↔ D.CoarselyContained S T := by
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  constructor
  · rintro ⟨R, hr⟩
    refine ⟨A * R + A, fun x hx ↦ ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hr _ (mem_image_of_mem _ hx)
    exact ⟨y, hy, (ha x y).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A he) A)⟩
  rintro ⟨R, hr⟩
  refine ⟨A * R + A, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hr x hx
  exact ⟨_, mem_image_of_mem _ hy, (ha x y).1.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left A he) A)⟩

theorem Connected.infinite_image_iff_of_embedding [D.LocallyFinite] (c : D.Connected)
    (d : E.Connected)
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    (f '' S).Infinite ↔ S.Infinite := by
  refine ⟨fun h hs ↦ h (hs.image f), fun h hs ↦ ?_⟩
  obtain ⟨A, ha⟩ := c.embedding_dist_bounds d hf
  apply h
  have fin (y : W) (hy : y ∈ f '' S) : {x | f x = y}.Finite := by
    obtain ⟨z, _, rfl⟩ := hy
    refine (c.finite_closedBall z A).subset fun x hx ↦ ?_
    have he := (ha x z).2
    rw [show f x = f z from hx, dist_self, mul_zero, zero_add] at he
    exact he
  exact (hs.biUnion fin).subset fun x hx ↦ mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ hx, rfl⟩

end SimpleGraph
