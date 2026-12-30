/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.LimitIntersection
public import GGT.GroupAction.SchreierMetric

/-!
# Common boundary classes of quasiconvex subgroups

**Sources.** Minasyan, [Lemma 9.1, pp. 42–43](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
credits Swenson for the intersection theorem. Compare Hruska,
[Proposition 9.4](https://arxiv.org/pdf/0801.4596#page=34),
for the coarse intersection of cosets in a proper left invariant metric.
Here we use two subgroups and the finite word balls of the ambient group.
-/

@[expose] public section

open SimpleGraph Set

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- A bound depending on the two subgroups and the two neighbourhood radii. -/
theorem near_inf [Finite ι] (H K : Subgroup G) (Q R : ℕ) :
    ∃ B : ℕ, ∀ z : G, (∃ a ∈ H, (mulCayley (range P.val)).dist z a ≤ Q) →
      (∃ b ∈ K, (mulCayley (range P.val)).dist z b ≤ R) →
      ∃ t ∈ H ⊓ K, (mulCayley (range P.val)).dist t z ≤ B := by
  let S := {g : G | P.wordLength g ≤ Q + R ∧ ∃ x ∈ H, x * g ∈ K}
  have hs : S.Finite := (P.finite_wordBall _).subset fun _ h ↦ h.1
  let := hs.fintype
  choose x hx he using fun g : S ↦ g.property.2
  obtain ⟨M, hm⟩ := (finite_range fun g : S ↦ P.wordLength (x g)).bddAbove
  refine ⟨M + Q, ?_⟩
  rintro z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
  have hab : P.wordLength (a⁻¹ * b) ≤ Q + R := by
    rw [← P.mulCayley_dist]
    exact P.mulCayley_connected.dist_triangle.trans (Nat.add_le_add (dist_comm.trans_le hza) hzb)
  let g : S := ⟨a⁻¹ * b, hab, a, ha, by simpa using hb⟩
  have hg : a * (g : G) = b := mul_inv_cancel_left _ _
  refine ⟨a * (x g)⁻¹, ⟨H.mul_mem ha (H.inv_mem (hx g)), ?_⟩, ?_⟩
  · have h := K.mul_mem hb (K.inv_mem (he g))
    rw [← hg, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at h
    exact h
  · refine P.mulCayley_connected.dist_triangle.trans
      (Nat.add_le_add ?_ (dist_comm.trans_le hza))
    rw [P.mulCayley_dist, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact hm (mem_range_self g)

theorem represented_inf_iff [Finite ι] {H K : Subgroup G} {C Q R : ℕ} {o : G}
    (ht : (mulCayley (range P.val)).HasThinTriangles C)
    (hh : (mulCayley (range P.val)).IsQuasiconvex Q (H : Set G))
    (hk : (mulCayley (range P.val)).IsQuasiconvex R (K : Set G))
    (x : (mulCayley (range P.val)).GromovBoundary o) :
    x.Represented (↑(H ⊓ K) : Set G) ↔ x.Represented H ∧ x.Represented K := by
  refine ⟨fun h ↦ ⟨h.mono fun _ hy ↦ hy.1, h.mono fun _ hy ↦ hy.2⟩, fun h ↦ ?_⟩
  have hn := (GromovBoundary.represented_neighbourhoods_iff P.mulCayley_connected ht hh hk).mpr h
  obtain ⟨B, hb⟩ := P.near_inf H K (2 * C + Q) (2 * C + R)
  exact hn.of_near P.mulCayley_connected (K := B) fun z hz ↦ hb z hz.1 hz.2

end Group.Generators
