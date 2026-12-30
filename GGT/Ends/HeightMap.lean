/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.HeightWidth
public import GGT.Ends.MatchFibres

/-!
# Comparing cosets of commensurators

**Source.** Abbott and Martínez-Pedroza,
[Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
[Proposition 4.9](https://arxiv.org/pdf/2404.16628#page=17) and
[Lemma 5.6](https://arxiv.org/pdf/2404.16628#page=22),
compare reduced pairs. Here we choose one match per coset of the
commensurator and use finite lifts to compare common stabilisers.
-/

@[expose] public section

open Set Subgroup Subgroup.Commensurable
open scoped Pointwise

namespace Subgroup

variable {G I : Type*} [Group G] (A : Subgroup G)

theorem fixingSubgroup_cosets (x : I → G) :
    fixingSubgroup G (range fun i ↦ (↑(x i) : G ⧸ A)) = ⨅ i, MulAut.conj (x i) • A := by
  ext g
  simp only [mem_fixingSubgroup_iff, forall_mem_range, ← MulAction.mem_stabilizer_iff,
    stabilizer_coset, mem_iInf]

theorem infinite_fixing_commensurator_iff [A.IsFiniteRelIndex (commensurator A)] [Finite I]
    (x : I → G) :
    Infinite (fixingSubgroup G (range fun i ↦ (↑(x i) : G ⧸ commensurator A))) ↔
      (↑(⨅ i, MulAut.conj (x i) • A) : Set G).Infinite := by
  have he := infinite_fixing_quotientMap_iff A.le_commensurator
    (finite_range fun i ↦ (↑(x i) : G ⧸ A))
  rw [← range_comp, fixingSubgroup_cosets] at he
  rw [← Set.infinite_coe_iff]
  exact he

end Subgroup

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    [Finite ι] [Finite κ] {A : Subgroup G} {B : Subgroup H}
    {f : G → H}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ u, Q.MatchesCosets f A B x u)
    (hr : ∀ u, ∃ x, Q.MatchesCosets f A B x u)

include hf

theorem commensurator_coset_eq_iff {x y : G} {u v : H}
    (hx : Q.MatchesCosets f A B x u) (hy : Q.MatchesCosets f A B y v) :
    (x : G ⧸ commensurator A) = ↑y ↔ (u : H ⧸ commensurator B) = ↑v := by
  rw [QuotientGroup.eq, QuotientGroup.eq, mem_commensurator_iff_conjugates,
    mem_commensurator_iff_conjugates]
  exact P.commensurable_iff_of_matches Q hf hy hx

include hl hr

theorem exists_commensurator_coset_equiv :
    ∃ e : (G ⧸ commensurator A) ≃ (H ⧸ commensurator B),
      ∀ x u, Q.MatchesCosets f A B x u → e ↑x = ↑u := by
  choose m hm using hl
  let j (p : G ⧸ commensurator A) : H ⧸ commensurator B := ↑(m p.out)
  have hj (x : G) (u : H) (h : Q.MatchesCosets f A B x u) : j ↑x = ↑u :=
    (P.commensurator_coset_eq_iff Q hf (hm _) h).mp (Quotient.out_eq _)
  have hi : Function.Injective j := by
    intro p q he
    have h := (P.commensurator_coset_eq_iff Q hf (hm p.out) (hm q.out)).mpr he
    exact (Quotient.out_eq p).symm.trans (h.trans (Quotient.out_eq q))
  have hs : Function.Surjective j := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hr u
    exact ⟨↑x, hj x u hx⟩
  exact ⟨Equiv.ofBijective j ⟨hi, hs⟩, hj⟩

variable [A.IsFiniteRelIndex (commensurator A)] [B.IsFiniteRelIndex (commensurator B)]

theorem exists_commensurator_intersection_equiv :
    ∃ e : (G ⧸ commensurator A) ≃ (H ⧸ commensurator B),
      (∀ x u, Q.MatchesCosets f A B x u → e ↑x = ↑u) ∧
      ∀ s : Set (G ⧸ commensurator A), s.Finite → s.Nonempty →
        (Infinite (fixingSubgroup G s) ↔ Infinite (fixingSubgroup H (e '' s))) := by
  obtain ⟨e, he⟩ := P.exists_commensurator_coset_equiv Q hf hl hr
  refine ⟨e, he, fun s hs hn ↦ ?_⟩
  have := hs.to_subtype
  have := hn.to_subtype
  let x (i : s) := i.val.out
  choose u hu using fun i : s ↦ hl (x i)
  have hx : (fun i : s ↦ (↑(x i) : G ⧸ commensurator A)) = Subtype.val :=
    funext fun i ↦ Quotient.out_eq i.val
  have hy : (fun i : s ↦ (↑(u i) : H ⧸ commensurator B)) = e ∘ Subtype.val := by
    rw [← hx]
    exact funext fun i ↦ (he _ _ (hu i)).symm
  have h := P.coset_intersection_infinite_iff Q hf (g := x) (h := u)
    (A := fun _ ↦ A) (B := fun _ ↦ B) hu
  rw [← A.infinite_fixing_commensurator_iff, ← B.infinite_fixing_commensurator_iff,
    hx, hy, range_comp, Subtype.range_coe] at h
  exact h

end Group.Generators
