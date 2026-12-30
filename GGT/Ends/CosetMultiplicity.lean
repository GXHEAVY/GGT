/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import Mathlib.GroupTheory.Commensurable

/-!
# How many cosets have commensurable stabilisers?

**Source.** Abbott and Martínez-Pedroza,
[Lemma 3.12](https://arxiv.org/pdf/2404.16628#page=11),
count the cosets at finite Hausdorff distance. For one subgroup we
identify the class with a quotient and track the fibres of a relation.
The algebraic argument needs no word metric.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Subgroup

open Commensurable

variable {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)

theorem le_commensurator : A ≤ commensurator A := by
  intro g hg
  rw [commensurator_mem_iff, conj_smul_eq_self_of_mem hg]

theorem mem_commensurator_iff_conjugates (x y : G) :
    x⁻¹ * y ∈ commensurator A ↔
      (MulAut.conj y • A).Commensurable (MulAut.conj x • A) := by
  rw [commensurator_mem_iff, map_mul, map_inv, mul_smul, Commensurable.inv_smul_iff]

/-- Left cosets with stabiliser commensurable to the stabiliser of xA. -/
def commensurableCosets (x : G) : Set (G ⧸ A) :=
  {q | ∃ y : G, (y : G ⧸ A) = q ∧ x⁻¹ * y ∈ commensurator A}

theorem mem_commensurableCosets (x y : G) :
    (y : G ⧸ A) ∈ A.commensurableCosets x ↔ x⁻¹ * y ∈ commensurator A := by
  refine ⟨?_, fun h ↦ ⟨y, rfl, h⟩⟩
  rintro ⟨z, hz, h⟩
  simpa [mul_assoc] using (commensurator A).mul_mem h
    (A.le_commensurator (QuotientGroup.eq.mp hz))

noncomputable def commensurableCosetsEquiv (x : G) :
    (commensurator A ⧸ A.subgroupOf (commensurator A)) ≃ A.commensurableCosets x := by
  let F (g : commensurator A) : A.commensurableCosets x :=
    ⟨↑(x * g.val), (A.mem_commensurableCosets _ _).mpr (by
      rw [inv_mul_cancel_left]
      exact g.property)⟩
  have he (g h : commensurator A) :
      F g = F h ↔ (g : commensurator A ⧸ A.subgroupOf (commensurator A)) = ↑h := by
    rw [Subtype.ext_iff, QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
    rfl
  refine Equiv.ofBijective (fun q ↦ F q.out) ⟨?_, ?_⟩
  · intro p q h
    exact (Quotient.out_eq p).symm.trans (((he _ _).mp h).trans (Quotient.out_eq q))
  · rintro ⟨q, y, rfl, hy⟩
    let g : commensurator A := ⟨x⁻¹ * y, hy⟩
    refine ⟨↑g, ((he _ g).mpr (Quotient.out_eq _)).trans ?_⟩
    apply Subtype.ext
    change (↑(x * (x⁻¹ * y)) : G ⧸ A) = ↑y
    rw [mul_inv_cancel_left]

theorem finite_commensurableCosets_iff (x : G) :
    (A.commensurableCosets x).Finite ↔ A.IsFiniteRelIndex (commensurator A) := by
  rw [← Set.finite_coe_iff, isFiniteRelIndex_iff_finiteIndex,
    finiteIndex_iff_finite_quotient]
  exact (A.commensurableCosetsEquiv x).symm.finite_iff

/-- Count partner cosets, allowing arbitrary representatives on either side. -/
def cosetPartners (R : G → H → Prop) (p : G ⧸ A) : Set (H ⧸ B) :=
  {q | ∃ (x : G) (y : H), (x : G ⧸ A) = p ∧ (y : H ⧸ B) = q ∧ R x y}

variable {A B} {R : G → H → Prop}
    (hc : ∀ ⦃x y u v⦄, R x u → R y v →
      (x⁻¹ * y ∈ commensurator A ↔ u⁻¹ * v ∈ commensurator B))

/-- A finite set meeting every partner bounds the number of partners. -/
theorem finite_cosetPartners_of_hits (p : G ⧸ A) {S : Set H} (hs : S.Finite)
    (hit : ∀ ⦃x y⦄, R x y → (x : G ⧸ A) = p → ∃ b ∈ y • (B : Set H), b ∈ S) :
    (A.cosetPartners B R p).Finite := by
  refine (hs.image (fun b : H ↦ (b : H ⧸ B))).subset ?_
  rintro _ ⟨x, y, hp, rfl, hr⟩
  obtain ⟨b, hb, h⟩ := hit hr hp
  exact ⟨b, h, (QuotientGroup.eq.mpr ((mem_leftCoset_iff y).mp hb)).symm⟩

/-- Take a maximum over one representative of each partner. -/
theorem bound_of_finite_cosetPartners {p : G ⧸ A} (hp : (A.cosetPartners B R p).Finite)
    (w : H → ℕ) : ∃ n, ∀ ⦃x y⦄, R x y → (x : G ⧸ A) = p →
      ∃ b ∈ y • (B : Set H), w b ≤ n := by
  obtain ⟨n, hn⟩ := (hp.image fun q ↦ w q.out).bddAbove
  refine ⟨n, fun x y h he ↦ ?_⟩
  let q : H ⧸ B := y
  have hq : q ∈ A.cosetPartners B R p := ⟨x, y, he, rfl, h⟩
  exact ⟨q.out, (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp (Quotient.out_eq q).symm),
    hn (mem_image_of_mem _ hq)⟩

include hc

theorem finite_cosetPartners_of_finiteRelIndex
    (hb : B.IsFiniteRelIndex (commensurator B)) (p : G ⧸ A) :
    (A.cosetPartners B R p).Finite := by
  rcases (A.cosetPartners B R p).eq_empty_or_nonempty with h | ⟨_, x, u, hx, _, hu⟩
  · rw [h]
    exact finite_empty
  refine ((B.finite_commensurableCosets_iff u).mpr hb).subset ?_
  rintro _ ⟨y, v, hy, rfl, hv⟩
  exact (B.mem_commensurableCosets u v).mpr ((hc hu hv).mp
    (A.le_commensurator (QuotientGroup.eq.mp (hx.trans hy.symm))))

theorem finiteRelIndex_of_finite_cosetPartners
    (hr : ∀ q, ∃ p, q ∈ A.cosetPartners B R p)
    (ha : A.IsFiniteRelIndex (commensurator A))
    (hfin : ∀ p, (A.cosetPartners B R p).Finite) :
    B.IsFiniteRelIndex (commensurator B) := by
  obtain ⟨_, x, u, _, _, hx⟩ := hr ↑(1 : H)
  apply (B.finite_commensurableCosets_iff u).mp
  refine (((A.finite_commensurableCosets_iff x).mpr ha).biUnion fun p _ ↦ hfin p).subset ?_
  intro q hq
  obtain ⟨_, y, v, _, rfl, hy⟩ := hr q
  have hv := (B.mem_commensurableCosets u v).mp hq
  exact mem_iUnion₂.mpr ⟨↑y, (A.mem_commensurableCosets x y).mpr ((hc hx hy).mpr hv),
    y, v, rfl, rfl, hy⟩

end Subgroup
