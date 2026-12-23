/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.Hyperbolicity
public import GGT.Tree.Hyperbolicity
public import GGT.BassSerre.Ends
public import GGT.BassSerre.HNNEnds

/-!
# Hyperbolicity from Bass–Serre trees

**Sources.** Löh,
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
and [§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174),
and *Groups acting on trees*,
[Theorems 4.3, 4.7 and 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
We use the vertex action, including the cases where the tree is finite or a line.
-/

public section

open SimpleGraph MulAction

/-- The orbit map to a locally finite tree detects hyperbolicity even if the
action has inversions or more than one vertex orbit. -/
theorem SimpleGraph.InvariantUnder.wordHyperbolic_of_isTree {G V : Type*}
    [Group G] [MulAction G V] {D : SimpleGraph V} (ha : D.InvariantUnder G)
    (t : D.IsTree) (o : V) [D.LocallyFinite] [Finite (orbitRel.Quotient G V)]
    [Finite (stabilizer G o)] : Group.WordHyperbolic G :=
  (ha.wordHyperbolic_iff t.connected o).mpr
    ⟨_, t.connected.hasThinTriangles_of_bound t.hasGromovProductBound⟩

namespace BassSerre

theorem wordHyperbolic {G : Type*} [Group G] (A B : Subgroup G) [Finite A] [Finite B]
    (t : (graph A B).IsTree) : Group.WordHyperbolic G := by
  let := Nat.finite_of_card_ne_zero (show Nat.card (orbitRel.Quotient G (Vertex A B)) ≠ 0
    by rw [card_vertex_orbits]; decide)
  let := locallyFinite_of_relIndex A B Subgroup.index_pos Subgroup.index_pos
  have : Finite (stabilizer G (left A B 1)) := by rw [stabilizer_left_one]; infer_instance
  exact (invariant A B).wordHyperbolic_of_isTree t (left A B 1)

namespace FreeProduct

open Monoid.Coprod

theorem wordHyperbolic (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    Group.WordHyperbolic (A ∗ B) := by
  have : Finite (first A B) := (Set.finite_range (inl : A →* A ∗ B)).to_subtype
  have : Finite (second A B) := (Set.finite_range (inr : B →* A ∗ B)).to_subtype
  exact BassSerre.wordHyperbolic _ _ (isTree A B)

end FreeProduct

namespace Amalgam

open Monoid Monoid.PushoutI

theorem wordHyperbolic {F : Bool → Type*} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    {H : Type*} [Group H] (φ : ∀ i, H →* F i) :
    Group.WordHyperbolic (PushoutI φ) := by
  have (i : Bool) : Finite (factor φ i) :=
    (Set.finite_range (of i : F i →* PushoutI φ)).to_subtype
  exact BassSerre.wordHyperbolic _ _ (isTree φ)

end Amalgam

namespace HNN

open HNNExtension

theorem wordHyperbolic {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (φ : A ≃* B) :
    Group.WordHyperbolic (HNNExtension G A B φ) := by
  let := Nat.finite_of_card_ne_zero (ne_of_eq_of_ne (card_vertex_orbits φ) one_ne_zero)
  let := locallyFinite φ
  have : Finite (stabilizer (HNNExtension G A B φ) (vertex φ 1)) := by
    rw [stabilizer_one]
    exact (Set.finite_range (of : G →* HNNExtension G A B φ)).to_subtype
  exact (invariant φ).wordHyperbolic_of_isTree (isTree φ) (vertex φ 1)

end HNN

end BassSerre
