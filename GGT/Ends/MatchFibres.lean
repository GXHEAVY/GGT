/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Ends.CosetMultiplicity
public import GGT.Ends.CommensuratorMap

/-!
# Finite index in the commensurator under selected matches

**Source.** Abbott and Martínez-Pedroza,
[Proposition 3.4, Theorem 3.9 and Lemma 3.12](https://arxiv.org/pdf/2404.16628#page=10),
give a uniformly finite-to-one induced map and invariance of reducibility
for quasi-isometries of pairs. We work with one subgroup on each side
and separate the two directions for a quasi-isometric embedding.
-/

@[expose] public section

open Set SimpleGraph Subgroup Subgroup.Commensurable
open scoped Pointwise

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] {A : Subgroup G} {B : Subgroup H}
    {f : G → H} {R : G → H → Prop}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hm : ∀ ⦃x u⦄, R x u → Q.MatchesCosets f A B x u)

theorem coarselyEqual_cosets_iff (A : Subgroup G) (x y : G) :
    (mulCayley (range P.val)).CoarselyEqual (x • (A : Set G)) (y • (A : Set G)) ↔
      (y : G ⧸ A) ∈ A.commensurableCosets x := by
  rw [mem_commensurableCosets, mem_commensurator_iff_conjugates,
    Commensurable.comm, ← coarselyEqual_iff_commensurable P]
  have c := P.mulCayley_connected
  have hx := P.coset_coarselyEqual x A
  have hy := P.coset_coarselyEqual y A
  exact ⟨fun h ↦ (hx.symm.trans h c).trans hy c,
    fun h ↦ (hx.trans h c).trans hy.symm c⟩

include hf hm

theorem commensurator_iff_of_selected_matches ⦃x y : G⦄ ⦃u v : H⦄ (hx : R x u) (hy : R y v) :
    x⁻¹ * y ∈ commensurator A ↔ u⁻¹ * v ∈ commensurator B := by
  rw [A.mem_commensurator_iff_conjugates, B.mem_commensurator_iff_conjugates]
  exact P.commensurable_iff_of_matches Q hf (hm hy) (hm hx)

theorem target_index_iff_finite_partners
    (hr : ∀ q, ∃ p, q ∈ A.cosetPartners B R p)
    (ha : A.IsFiniteRelIndex (commensurator A)) :
    B.IsFiniteRelIndex (commensurator B) ↔ ∀ p, (A.cosetPartners B R p).Finite := by
  have h := P.commensurator_iff_of_selected_matches Q hf hm
  exact ⟨finite_cosetPartners_of_finiteRelIndex h,
    finiteRelIndex_of_finite_cosetPartners h hr ha⟩

theorem source_index_iff_finite_partners
    (hl : ∀ p, ∃ q, p ∈ B.cosetPartners A (flip R) q)
    (hb : B.IsFiniteRelIndex (commensurator B)) :
    A.IsFiniteRelIndex (commensurator A) ↔ ∀ q, (B.cosetPartners A (flip R) q).Finite := by
  have h : ∀ ⦃u v x y⦄, flip R u x → flip R v y →
      (u⁻¹ * v ∈ commensurator B ↔ x⁻¹ * y ∈ commensurator A) :=
    fun _ _ _ _ hx hy ↦ (P.commensurator_iff_of_selected_matches Q hf hm hx hy).symm
  exact ⟨finite_cosetPartners_of_finiteRelIndex h,
    finiteRelIndex_of_finite_cosetPartners h hl hb⟩

/-- For fixed a, all target cosets paired to aA must meet one ball about f(a). -/
theorem target_index_iff_image_bound
    (hr : ∀ q, ∃ p, q ∈ A.cosetPartners B R p)
    (ha : A.IsFiniteRelIndex (commensurator A)) :
    B.IsFiniteRelIndex (commensurator B) ↔
    ∀ a, ∃ n : ℕ, ∀ ⦃x u⦄, R x u → a ∈ x • (A : Set G) →
      ∃ b ∈ u • (B : Set H), (mulCayley (range Q.val)).dist (f a) b ≤ n := by
  constructor
  · intro hb a
    have hp := (P.target_index_iff_finite_partners Q hf hm hr ha).mp hb ↑a
    obtain ⟨n, hn⟩ := bound_of_finite_cosetPartners hp
      (fun b ↦ (mulCayley (range Q.val)).dist (f a) b)
    exact ⟨n, fun x u h he ↦ hn h (QuotientGroup.eq.mpr ((mem_leftCoset_iff x).mp he))⟩
  intro hd
  let := Q.mulCayley_locallyFinite
  apply (P.target_index_iff_finite_partners Q hf hm hr ha).mpr
  intro p
  obtain ⟨n, hn⟩ := hd p.out
  apply finite_cosetPartners_of_hits p (Q.mulCayley_connected.finite_closedBall (f p.out) n)
  intro x u h hp
  have hx := QuotientGroup.eq.mp (hp.trans (Quotient.out_eq p).symm)
  obtain ⟨b, hb, he⟩ := hn h ((mem_leftCoset_iff _).mpr hx)
  exact ⟨b, hb, dist_comm.trans_le he⟩

/-- For fixed b, all source cosets paired to bB must have images near b. -/
theorem source_index_iff_coset_bound
    (hl : ∀ p, ∃ q, p ∈ B.cosetPartners A (flip R) q)
    (hb : B.IsFiniteRelIndex (commensurator B)) :
    A.IsFiniteRelIndex (commensurator A) ↔
    ∀ b, ∃ n : ℕ, ∀ ⦃x u⦄, R x u → b ∈ u • (B : Set H) →
      ∃ a ∈ x • (A : Set G), (mulCayley (range Q.val)).dist (f a) b ≤ n := by
  constructor
  · intro ha b
    have hp := (P.source_index_iff_finite_partners Q hf hm hl hb).mp ha ↑b
    obtain ⟨n, hn⟩ := bound_of_finite_cosetPartners hp
      (fun a ↦ (mulCayley (range Q.val)).dist (f a) b)
    exact ⟨n, fun x u h he ↦ hn (x := u) (y := x) h
      (QuotientGroup.eq.mpr ((mem_leftCoset_iff u).mp he))⟩
  intro hd
  let := P.mulCayley_locallyFinite
  let := Q.mulCayley_locallyFinite
  apply (P.source_index_iff_finite_partners Q hf hm hl hb).mpr
  intro q
  obtain ⟨n, hn⟩ := hd q.out
  let S := {a | (mulCayley (range Q.val)).dist (f a) q.out ≤ n}
  have hs : S.Finite := by
    by_contra h
    have hi := (P.mulCayley_connected.infinite_image_iff_of_embedding
      Q.mulCayley_connected hf).mpr (show S.Infinite from h)
    exact hi ((Q.mulCayley_connected.finite_closedBall q.out n).subset (image_subset_iff.mpr
      fun _ ha ↦ ha))
  apply finite_cosetPartners_of_hits q hs
  intro u x h hq
  have hu := QuotientGroup.eq.mp (hq.trans (Quotient.out_eq q).symm)
  exact hn h ((mem_leftCoset_iff _).mpr hu)

end Group.Generators
