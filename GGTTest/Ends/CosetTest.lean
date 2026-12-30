/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.IntersectionMap
import GGT.Examples.GridProjection

/-!
# Two disjoint rails and the need for a nonempty family

**Source.** Compare Bowditch,
[§15, p. 69](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70).
The line embeds in the axial grid without coarsely dense image.
-/

open SimpleGraph PeriodicLine AxialGrid Set

set_option linter.privateModule false

namespace CosetTest

theorem c : graph.Connected := isMedianGraph.connected

theorem embedding {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}
    (u : D.Connected) (v : E.Connected) {f : V → W}
    (he : ∀ x y, E.dist (f x) (f y) = D.dist x y) :
    let := u.vertexMetric
    let := v.vertexMetric
    Metric.QuasiIsometricEmbedding f := by
  let := u.vertexMetric
  let := v.vertexMetric
  have h (i j : V) : Dist.dist (f i) (f j) = Dist.dist i j := congrArg Nat.cast (he i j)
  exact ⟨1, 0, le_rfl, le_rfl, by simp [h]⟩

def rail (b : Bool) : Set (ℤ × ℤ) := {p | p.2 = if b then 1 else 0}

example : Disjoint (rail false) (rail true) := by
  simp [Set.disjoint_left, rail]

theorem matched (b : Bool) : graph.CoarselyEqual (horizontal '' univ) (rail b) := by
  constructor
  · refine ⟨1, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    refine ⟨(i, if b then 1 else 0), rfl, ?_⟩
    cases b <;> simp [dist_eq, horizontal]
  · refine ⟨1, fun p hp ↦ ⟨_, mem_image_of_mem _ (mem_univ p.1), ?_⟩⟩
    change p.2 = if b then 1 else 0 at hp
    cases b <;> simp [dist_eq, horizontal, hp]

example : graph.IsCoarseIntersection rail (horizontal '' univ) := by
  have hs : line.IsCoarseIntersection (fun _ : Bool ↦ univ) univ :=
    fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h true⟩
  refine hs.image connected c (embedding connected c ?_) matched
  intro i j
  rw [dist_eq, show line.dist i j = (j - i).natAbs from geodesic.dist i j]
  simp [horizontal]

example : ¬graph.IsCoarseIntersection (fun _ : Empty ↦ univ) (horizontal '' univ) := by
  intro h
  obtain ⟨R, hr⟩ := (h univ).mpr (fun i ↦ i.elim)
  obtain ⟨_, ⟨x, _, rfl⟩, he⟩ := hr (0, (R : ℤ) + 1) (mem_univ _)
  simp only [dist_eq, horizontal] at he
  omega

open scoped Pointwise

example {G ι I : Type*} [Group G] [Finite ι] [Finite I] [Nonempty I]
    (P : Group.Generators G ι) (g k : I → G) (H K : I → Subgroup G)
    (hm : ∀ i, (mulCayley (range P.val)).CoarselyEqual (g i • (H i : Set G))
      (k i • (K i : Set G))) :
    (↑(⨅ i, MulAut.conj (g i) • H i) : Set G).Infinite ↔
      (↑(⨅ i, MulAut.conj (k i) • K i) : Set G).Infinite := by
  have he : let := P.mulCayley_connected.vertexMetric
            Metric.QuasiIsometricEmbedding (id : G → G) := by
    let := P.mulCayley_connected.vertexMetric
    exact (Metric.QuasiIsometry.id _).1
  apply P.coset_intersection_infinite_iff P he
  intro i
  rw [image_id]
  exact hm i

end CosetTest
