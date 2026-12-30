/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.CosetIntersection

/-!
# Transporting intersections of conjugates

**Sources.** Bowditch, [§15, p. 69](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70),
gives preservation of coarse intersections by embeddings.
Abbott and Martínez-Pedroza, [Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
test infinitude for a quasi-isometry of pairs. Here we match
a selected finite nonempty family and also transport its classes
if the target has uniformly thin triangles.
-/

@[expose] public section

open SimpleGraph Set
open scoped Pointwise

namespace Group.Generators

variable {G H ι κ I : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] [Finite I] [Nonempty I]
    {f : G → H} {g : I → G} {h : I → H} {A : I → Subgroup G} {B : I → Subgroup H}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hm : ∀ i, (mulCayley (range Q.val)).CoarselyEqual (f '' (g i • (A i : Set G)))
      (h i • (B i : Set H)))

include hf hm

theorem coset_intersection_image :
    (mulCayley (range Q.val)).CoarselyEqual (f '' (↑(⨅ i, MulAut.conj (g i) • A i) : Set G))
      (↑(⨅ i, MulAut.conj (h i) • B i) : Set H) :=
  ((P.coset_coarseIntersection g A).image P.mulCayley_connected Q.mulCayley_connected hf hm).unique
    (Q.coset_coarseIntersection h B)

theorem coset_intersection_infinite_iff :
    (↑(⨅ i, MulAut.conj (g i) • A i) : Set G).Infinite ↔
      (↑(⨅ i, MulAut.conj (h i) • B i) : Set H).Infinite := by
  let := P.mulCayley_locallyFinite
  let := Q.mulCayley_locallyFinite
  have he := P.coset_intersection_image Q hf hm
  rw [← P.mulCayley_connected.infinite_image_iff_of_embedding Q.mulCayley_connected hf]
  exact ⟨he.1.infinite Q.mulCayley_connected, he.2.infinite Q.mulCayley_connected⟩

theorem coset_intersection_represented_iff {o : G} {C : ℕ}
    (ht : (mulCayley (range Q.val)).HasThinTriangles C)
    (p : H) (x : (mulCayley (range P.val)).GromovBoundary o) :
    (GromovBoundary.map P.mulCayley_connected Q.mulCayley_connected ht hf p x).Represented
      (↑(⨅ i, MulAut.conj (h i) • B i) : Set H) ↔
      x.Represented (↑(⨅ i, MulAut.conj (g i) • A i) : Set G) := by
  rw [← GromovBoundary.represented_image_iff P.mulCayley_connected Q.mulCayley_connected ht hf p]
  obtain ⟨⟨R, hr⟩, ⟨L, hl⟩⟩ := P.coset_intersection_image Q hf hm
  constructor
  · intro hx
    refine hx.of_near Q.mulCayley_connected (K := L) fun y hy ↦ ?_
    obtain ⟨z, hz, he⟩ := hl y hy
    exact ⟨z, hz, dist_comm.trans_le he⟩
  intro hx
  refine hx.of_near Q.mulCayley_connected (K := R) fun y hy ↦ ?_
  obtain ⟨z, hz, he⟩ := hr y hy
  exact ⟨z, hz, dist_comm.trans_le he⟩

end Group.Generators
