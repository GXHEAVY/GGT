/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.HNNIncidence
public import GGT.Tree.Action
public import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The action of an HNN extension on its tree

**Source.** *Groups acting on trees*,
[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
The stable letter translates the line of its powers by one edge.
The fixed point argument of Exercise 4.14 applies to each finite subgroup.
-/

@[expose] public section

namespace BassSerre.HNN

open HNNExtension SimpleGraph MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

def act (g : E) : graph φ ≃g graph φ := (invariant φ).aut g

@[simp] theorem act_vertex (h g : E) : act φ h (vertex φ g) = vertex φ (h * g) := rfl

theorem not_invertsEdge (h : E) : ¬ InvertsEdge (act φ h) := by
  rintro ⟨x, ⟨g, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩, hx⟩
  · rw [he, act_vertex, ← mul_assoc] at hx
    exact no_reverse φ g (h * g) hx.symm he.symm
  · rw [he, act_vertex] at hx
    rw [act_vertex, ← mul_assoc] at he
    exact no_reverse φ g (h * g) he.symm hx.symm

theorem fixed_iff (h : E) :
    (∃ x, act φ h x = x) ↔ ∃ g, g⁻¹ * h * g ∈ base φ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := exists_vertex φ x
    rw [act_vertex, eq_comm, vertex_eq, ← mul_assoc] at hx
    exact ⟨g, hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨vertex φ g, ((vertex_eq φ g (h * g)).mpr (by rwa [← mul_assoc])).symm⟩

theorem translates_iff (h : E) :
    (∃ l m, TranslatesLine (act φ h) l m) ↔ ∀ g, g⁻¹ * h * g ∉ base φ := by
  rw [(isTree φ).translates_iff_no_fixed (not_invertsEdge φ h), fixed_iff, not_exists]

theorem finite_subgroup (K : Subgroup E) [Finite K] :
    ∃ g, K ≤ (base φ).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨x, hx⟩ := (isTree φ).finite_subgroup_le_stabilizer (invariant φ) K
    (fun k _ ↦ not_invertsEdge φ k)
  obtain ⟨g, rfl⟩ := exists_vertex φ x
  exact ⟨g, by rwa [stabilizer_vertex] at hx⟩

def axis (i : ℤ) : Vertex φ := vertex φ (t ^ i)

theorem stable_translates : TranslatesLine (act φ t) (axis φ) 1 := by
  refine ⟨(isTree φ).isGeodesicLine ?_ ?_, Nat.one_pos, ?_⟩
  · intro i
    unfold axis
    rw [zpow_add, zpow_one]
    exact adj φ _
  · intro i
    unfold axis
    rw [show i + 2 = i + 1 + 1 by omega, zpow_add, zpow_add, zpow_one]
    intro he
    exact no_reverse φ (t ^ i) (t ^ i * t) he rfl
  · intro i
    simp only [axis, act_vertex, Nat.cast_one, add_comm i, zpow_add, zpow_one]

theorem valence [Finite (G ⧸ A)] [Finite (G ⧸ B)] (x : Vertex φ) :
    ((graph φ).neighborSet x).ncard = B.index + A.index := by
  obtain ⟨g, rfl⟩ := exists_vertex φ x
  change Nat.card ((graph φ).neighborSet (vertex φ g)) = _
  rw [← Nat.card_congr (neighbors φ g), Nat.card_sum, Subgroup.index_eq_card,
    Subgroup.index_eq_card]

/-- If both associated subgroups are the whole base, every vertex lies on the axis. -/
theorem axis_bijective (ha : A = ⊤) (hb : B = ⊤) : Function.Bijective (axis φ) := by
  refine ⟨(stable_translates φ).1.injective,
    (stable_translates φ).1.surjective_of_degree_two (connected φ) ?_⟩
  subst A B
  intro x
  rw [valence, Subgroup.index_top]

/-- The cyclic subgroup of a torsion element fixes a vertex. -/
theorem torsionFree_iff : IsMulTorsionFree E ↔ IsMulTorsionFree G := by
  constructor
  · intro h
    exact (of_injective φ).isMulTorsionFree of
  · intro h
    apply IsMulTorsionFree.of_not_isOfFinOrder
    intro a ha hf
    let := IsOfFinOrder.finite_zpowers hf
    obtain ⟨g, hg⟩ := finite_subgroup φ (Subgroup.zpowers a)
    obtain ⟨_, ⟨b, rfl⟩, he⟩ := hg (Subgroup.mem_zpowers a)
    let f := (MulAut.conj g).toMonoidHom.comp (of : G →* E)
    have hi : Function.Injective f := (MulAut.conj g).injective.comp (of_injective φ)
    change f b = a at he
    rw [← he] at hf ha
    exact not_isOfFinOrder_of_isMulTorsionFree
      (show b ≠ 1 from fun e ↦ ha (by rw [e, map_one])) (hi.isOfFinOrder_iff.mp hf)

end BassSerre.HNN
