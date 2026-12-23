/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Translate
public import GGT.Ends.InfiniteComponents
public import GGT.Tree.Expansion
import Mathlib.Order.Preorder.Finite

/-!
# Counting disjoint cuts by the external boundary

**Source.** Lyons and Peres, *Probability on Trees and Networks*,
[Exercise 7.3 and proof of Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf).
We adapt the deterministic count of branching points to disjoint finite sets.
-/

@[expose] public section

namespace SimpleGraph

open Set Opposite

variable {V ι : Type*} {D : SimpleGraph V}

/-- Removing the indicated set leaves at least three infinite components. -/
def SeparatesThree (D : SimpleGraph V) (K : Set V) : Prop :=
  ∃ A B C : D.ComponentCompl K, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    A.supp.Infinite ∧ B.supp.Infinite ∧ C.supp.Infinite

theorem SeparatesThree.exists_two {K : Set V} (hs : D.SeparatesThree K)
    (U : D.ComponentCompl K) :
    ∃ A B : D.ComponentCompl K, A ≠ U ∧ B ≠ U ∧ A ≠ B ∧ A.supp.Infinite ∧ B.supp.Infinite := by
  obtain ⟨A, B, C, hab, hac, hbc, ha, hb, hc⟩ := hs
  by_cases h : A = U
  · subst U
    exact ⟨B, C, hab.symm, hac.symm, hbc, hb, hc⟩
  by_cases h' : B = U
  · subst U
    exact ⟨A, C, hab, hbc.symm, hac, ha, hc⟩
  exact ⟨A, B, h, h', hab, ha, hb⟩

variable (c : D.Connected) [D.LocallyFinite] {I : Finset ι} (K : ι → Finset V)

include c

/-- In a finite family of mutually nonseparating cuts, one cut sees all the
others on the same side. Maximise a component by inclusion. -/
theorem Connected.exists_outer_cut (hn : I.Nonempty) (hne : ∀ i ∈ I, (K i).Nonempty)
    (hsep : ∀ i ∈ I, D.SeparatesThree (K i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ C : D.ComponentCompl (K i), (K j : Set V) ⊆ C.supp) :
    ∃ i ∈ I, ∃ C : D.ComponentCompl (K i), ∀ j ∈ I, i ≠ j → (K j : Set V) ⊆ C.supp := by
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  have : ∀ i : I, Finite (D.ComponentCompl (K i)) := fun i ↦ componentCompl_finite _
  let T := Σ i : I, D.ComponentCompl (K i)
  let f : T → Set V := fun q ↦ q.2.supp
  obtain ⟨k, hk⟩ := hn
  obtain ⟨C, _⟩ := hsep k hk
  have hu : (univ : Set T).Nonempty := ⟨⟨⟨k, hk⟩, C⟩, trivial⟩
  obtain ⟨⟨⟨i, hi⟩, U⟩, _, hm⟩ := (Set.toFinite _).exists_maximalFor f _ hu
  refine ⟨i, hi, U, fun j hj hij ↦ ?_⟩
  obtain ⟨A, ha⟩ := hd i hi j hj hij
  obtain ⟨B, hb⟩ := hd j hj i hi hij.symm
  by_cases he : U = A
  · exact he.symm ▸ ha
  have hsub := ComponentCompl.subset_of_cut_subset c (hne i hi) hb
    ((ComponentCompl.pairwise_disjoint he).mono_right ha)
  have hrev : B.supp ⊆ U.supp := hm (j := ⟨⟨j, hj⟩, B⟩) trivial hsub
  obtain ⟨x, hx⟩ := hne i hi
  exact ((hrev (hb hx)).choose hx).elim

/-- A set meeting each infinite component of each cut must have at least two
more vertices than there are cuts. -/
theorem Connected.card_add_two_le_of_cuts (hn : I.Nonempty) (hne : ∀ i ∈ I, (K i).Nonempty)
    (hsep : ∀ i ∈ I, D.SeparatesThree (K i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ C : D.ComponentCompl (K i), (K j : Set V) ⊆ C.supp)
    (X : Finset V)
    (hw : ∀ i ∈ I, ∀ C : D.ComponentCompl (K i), C.supp.Infinite → ∃ x ∈ X, x ∈ C) :
    I.card + 2 ≤ X.card := by
  classical
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    obtain ⟨i, hi, U, hu⟩ := c.exists_outer_cut K hn hne hsep hd
    obtain ⟨A, B, hau, hbu, hab, ha, hb⟩ := (hsep i hi).exists_two U
    obtain ⟨x, hx, hxa⟩ := hw i hi A ha
    obtain ⟨y, hy, hyb⟩ := hw i hi B hb
    have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp
      (ComponentCompl.pairwise_disjoint hab) hxa (h.symm ▸ hyb)
    by_cases hs : (I.erase i).Nonempty
    · have sub := Finset.erase_subset i I
      have hle := ih (I.erase i) (Finset.erase_ssubset hi) hs
        (fun j hj ↦ hne j (sub hj)) (fun j hj ↦ hsep j (sub hj))
        (fun j hj k hk ↦ hd j (sub hj) k (sub hk)) (X.erase x)
      have h := hle (by
        intro j hj C hC
        obtain ⟨z, hz, hz'⟩ := hw j (sub hj) C hC
        by_cases he : z = x
        · subst z
          have hj' := (Finset.mem_erase.mp hj).1
          obtain ⟨F, hf⟩ := hd j (sub hj) i hi hj'
          have ho := hu j (sub hj) hj'.symm
          have hxf := ComponentCompl.subset_of_cut_subset c (hne i hi) hf
            ((ComponentCompl.pairwise_disjoint hau).mono_right ho) hxa
          have hyf := ComponentCompl.subset_of_cut_subset c (hne i hi) hf
            ((ComponentCompl.pairwise_disjoint hbu).mono_right ho) hyb
          have heq := hxf.choose_spec.symm.trans hz'.choose_spec
          exact ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, heq ▸ hyf⟩
        exact ⟨z, Finset.mem_erase.mpr ⟨he, hz⟩, hz'⟩)
      rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hx] at h
      omega
    · obtain ⟨P, Q, R, hpq, hpr, hqr, hp, hq, hr⟩ := hsep i hi
      obtain ⟨p, hpx, hpp⟩ := hw i hi P hp
      obtain ⟨q, hqx, hqq⟩ := hw i hi Q hq
      obtain ⟨r, hrx, hrr⟩ := hw i hi R hr
      have pq : p ≠ q := fun h ↦ hpq (hpp.choose_spec.symm.trans
        (show p ∈ Q from h.symm ▸ hqq).choose_spec)
      have pr : p ≠ r := fun h ↦ hpr (hpp.choose_spec.symm.trans
        (show p ∈ R from h.symm ▸ hrr).choose_spec)
      have qr : q ≠ r := fun h ↦ hqr (hqq.choose_spec.symm.trans
        (show q ∈ R from h.symm ▸ hrr).choose_spec)
      have hle : 1 < (X.erase p).card := Finset.one_lt_card.mpr
        ⟨q, Finset.mem_erase.mpr ⟨pq.symm, hqx⟩, r, Finset.mem_erase.mpr ⟨pr.symm, hrx⟩, qr⟩
      rw [Finset.card_erase_of_mem hpx] at hle
      have := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hs)
      rw [Finset.card_erase_of_mem hi] at this
      omega

/-- Disjoint connected cuts inside a finite region can be counted at its
external boundary. We only need each cut to lie in one component outside
each other cut. -/
theorem Connected.card_add_two_le_externalBoundary (hn : I.Nonempty)
    (hne : ∀ i ∈ I, (K i).Nonempty) (hsep : ∀ i ∈ I, D.SeparatesThree (K i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ C : D.ComponentCompl (K i), (K j : Set V) ⊆ C.supp)
    {s : Finset V} (hs : ∀ i ∈ I, K i ⊆ s) :
    I.card + 2 ≤ (D.externalBoundary s).ncard := by
  classical
  have hf := finite_externalBoundary (D := D) (fun x ↦ Set.toFinite _) s.finite_toSet
  rw [← show hf.toFinset.card = (D.externalBoundary s).ncard by
    rw [← Set.ncard_coe_finset, hf.coe_toFinset]]
  apply c.card_add_two_le_of_cuts K hn hne hsep hd
  intro i hi C hC
  obtain ⟨e, he⟩ := c.exists_end_of_infinite_component hC
  have hsn : (s : Set V).Nonempty := (hne i hi).mono (hs i hi)
  obtain ⟨⟨x, y⟩, hx, hy, ha⟩ :=
    ComponentCompl.exists_adj_boundary_pair c.preconnected hsn (e.val (op s))
  refine ⟨x, hf.mem_toFinset.mpr (mem_externalBoundary.mpr ⟨⟨y, hy, ha.symm⟩, hx.choose⟩), ?_⟩
  rw [← he]
  exact end_subset e (hs i hi) hx

end SimpleGraph
