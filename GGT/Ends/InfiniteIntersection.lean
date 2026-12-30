/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Accumulation
public import GGT.Ends.QuasiconvexInf
public import GGT.Ends.Cayley

/-!
# Infinite intersections detected by projection

**Sources.** Minasyan, [Lemma 5.3(a)](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=26)
and [Lemma 9.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
relates finiteness and intersections to limit sets. Dey and Kapovich,
[proof of Proposition 2.14](https://arxiv.org/pdf/2301.02354v3#page=18),
use disjoint limit sets to bound projections in an amalgam.
We test an entire subgroup with a fixed error allowance.
-/

@[expose] public section

open SimpleGraph Set

theorem SimpleGraph.Connected.infinite_iff_represented {V : Type*} {D : SimpleGraph V}
    [D.LocallyFinite] (c : D.Connected) (o : V) (S : Set V) :
    S.Infinite ↔ ∃ b : D.GromovBoundary o, b.Represented S := by
  constructor
  · intro h
    choose r hr he using fun k ↦ h.exists_notMem_finite (c.finite_closedBall o k)
    have hu (k : ℕ) : ∃ i, k < D.dist o (r i) :=
      ⟨k, by rw [dist_comm]; exact Nat.lt_of_not_ge (he k)⟩
    obtain ⟨f, _, _, _, _, hg, _⟩ := c.subsequence_ray hu
    exact ⟨GromovBoundary.mk ⟨_, hg⟩, ⟨_, rfl, fun i ↦ hr (f i)⟩⟩
  rintro ⟨_, r, _, hr⟩ h
  obtain ⟨N, hN⟩ := (h.image (D.dist o)).bddAbove
  obtain ⟨i, hi⟩ := r.property.escapes N
  exact (hi i le_rfl).not_ge (hN (mem_image_of_mem _ (hr i)))

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]
    {H K : Subgroup G} {C Q R A : ℕ}

theorem infinite_inf_iff_common (ht : (mulCayley (range P.val)).HasThinTriangles C)
    (hh : (mulCayley (range P.val)).IsQuasiconvex Q H)
    (hk : (mulCayley (range P.val)).IsQuasiconvex R K) (o : G) :
    (↑(H ⊓ K) : Set G).Infinite ↔
      ∃ b : (mulCayley (range P.val)).GromovBoundary o, b.Represented H ∧ b.Represented K := by
  let := P.mulCayley_locallyFinite
  rw [P.mulCayley_connected.infinite_iff_represented o]
  exact exists_congr fun b ↦ P.represented_inf_iff ht hh hk b

theorem infinite_inf_iff_unbounded (ht : (mulCayley (range P.val)).HasThinTriangles C)
    (hh : (mulCayley (range P.val)).IsQuasiconvex Q H)
    (hk : (mulCayley (range P.val)).IsQuasiconvex R K) (o : G) {p : G → G}
    (hp : ∀ x ∈ H, (mulCayley (range P.val)).IsNearMinimizer A K x (p x)) :
    (↑(H ⊓ K) : Set G).Infinite ↔
      ∀ n : ℕ, ∃ x ∈ H, n < (mulCayley (range P.val)).dist o (p x) := by
  let := P.mulCayley_locallyFinite
  rw [P.infinite_inf_iff_common ht hh hk o]
  exact hk.common_iff_unbounded P.mulCayley_connected ht o hp

end Group.Generators
