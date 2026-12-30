/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.CosetEnds
public import GGT.BassSerre.ProductIndex
public import GGT.BassSerre.HNNAction
public import GGT.Tree.Splitting

/-!
# The splitting-to-ends direction of Stallings' theorem

**Source.** Calegari, *Combinatorial Foundations*,
[Thm. 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7).
The edge group is finite. We impose no index bound on its images, but both
inclusions in an amalgam must be proper.
-/

public section

namespace BassSerre

open SimpleGraph MulAction Subgroup

variable {G : Type*} [Group G] {ι : Type*} [Finite ι]

private theorem finite_pair_stabilizer {V : Type*} [MulAction G V] (u v : V)
    (g : G) (K : Subgroup G) [Finite K]
    (h : ∀ k : G, k • u = u → k • v = v → g⁻¹ * k * g ∈ K) :
    Finite (stabilizer G (u, v)) := by
  let f (k : stabilizer G (u, v)) : K :=
    ⟨g⁻¹ * k.val * g, h k.val (congrArg Prod.fst (mem_stabilizer_iff.mp k.property))
      (congrArg Prod.snd (mem_stabilizer_iff.mp k.property))⟩
  apply Finite.of_injective f
  intro a b he
  have e : g⁻¹ * a.val * g = g⁻¹ * b.val * g := congrArg Subtype.val he
  exact Subtype.ext (mul_left_cancel (mul_right_cancel e))

theorem nontrivial_ends (A B : Subgroup G) (t : (graph A B).IsTree)
    [Finite ↥(A ⊓ B)] (ha : ¬ A ≤ B) (hb : ¬ B ≤ A) (P : Group.Generators G ι) :
    Nontrivial (mulCayley (Set.range P.val)).end := by
  obtain ⟨_, _, h, _⟩ := exists_translation A B t ha hb
  apply h.nontrivial_ends t _ P
  intro u v huv
  obtain ⟨g, hg⟩ := exists_edge A B (e := s(u, v)) huv
  apply finite_pair_stabilizer u v g (A ⊓ B)
  intro k hu hv
  rw [← fixes_edge_iff, ← map_edge, hg, Sym2.map_mk]
  exact congrArg₂ Sym2.mk hu hv

namespace HNN

open HNNExtension

theorem finite_adj_stabilizer {A B : Subgroup G} (φ : A ≃* B) [Finite A]
    (u v : Vertex φ) (huv : (graph φ).Adj u v) :
    Finite (stabilizer (HNNExtension G A B φ) (u, v)) := by
  have : Finite B := Finite.of_equiv _ φ.toEquiv
  have : Finite (B.map (of : G →* HNNExtension G A B φ)) :=
    ((Set.toFinite (B : Set G)).image _).to_subtype
  obtain ⟨g, hg⟩ := exists_edge φ (e := s(u, v)) huv
  apply finite_pair_stabilizer u v g (B.map of)
  intro k hu hv
  rw [← fixes_edge_iff, ← map_edge, hg, Sym2.map_mk]
  exact congrArg₂ Sym2.mk hu hv

theorem nontrivial_ends {A B : Subgroup G} (φ : A ≃* B) [Finite A]
    (P : Group.Generators (HNNExtension G A B φ) ι) :
    Nontrivial (mulCayley (Set.range P.val)).end :=
  (stable_translates φ).nontrivial_ends (isTree φ) (finite_adj_stabilizer φ) P

end HNN

namespace Amalgam

open Monoid Monoid.PushoutI

theorem nontrivial_ends {F : Bool → Type*} [∀ i, Group (F i)] {H : Type*} [Group H] [Finite H]
    (φ : ∀ i, H →* F i) (hi : ∀ i, Function.Injective (φ i))
    (hp : ∀ i, ¬ Function.Surjective (φ i)) (P : Group.Generators (PushoutI φ) ι) :
    Nontrivial (mulCayley (Set.range P.val)).end := by
  have : Finite ↥(factor φ false ⊓ factor φ true) := by
    rw [factor, factor, inf_of_range_eq_base_range hi (by decide : false ≠ true)]
    exact (Set.finite_range (base φ)).to_subtype
  apply BassSerre.nontrivial_ends _ _ (isTree φ) _ _ P
  · rw [← relIndex_eq_one, factor_relIndex φ hi (by decide : false ≠ true),
      index_eq_one, MonoidHom.range_eq_top]
    exact hp false
  · rw [← relIndex_eq_one, factor_relIndex φ hi (by decide : true ≠ false),
      index_eq_one, MonoidHom.range_eq_top]
    exact hp true

end Amalgam

namespace FreeProduct

open Monoid.Coprod

theorem nontrivial_ends {A B : Type*} [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    (P : Group.Generators (A ∗ B) ι) : Nontrivial (mulCayley (Set.range P.val)).end := by
  have : Finite ↥(first A B ⊓ second A B) := by rw [inf_eq_bot]; infer_instance
  apply BassSerre.nontrivial_ends _ _ (isTree A B) _ _ P
  · rw [← relIndex_eq_one, first_relIndex, Nat.card_eq_one_iff_unique]
    exact fun h ↦ not_subsingleton A h.1
  · rw [← relIndex_eq_one, second_relIndex, Nat.card_eq_one_iff_unique]
    exact fun h ↦ not_subsingleton B h.1

end FreeProduct

end BassSerre
