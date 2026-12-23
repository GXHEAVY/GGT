/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.FreeGroup.CayleyTree
public import GGT.Tree.Interval

/-!
# Free actions from labelled forests

**Source.** F. M. Schneider, [Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6).
If signed generators send each vertex to distinct neighbours in a forest,
a reduced word traces a path without backtracking.
-/

public section

open SimpleGraph Function

namespace FreeGroup

variable {α X : Type*} {T : SimpleGraph X} (ρ : FreeGroup α →* Equiv.Perm X)

private lemma act_cons (a : α × Bool) (w : List (α × Bool)) (x : X) :
    ρ (mk (a :: w)) x = ρ (mk [a]) (ρ (mk w) x) := by
  rw [← Equiv.Perm.mul_apply, ← _root_.map_mul, mul_mk]
  rfl

private lemma act_opposite (a : α × Bool) (x : X) :
    ρ (mk [(a.1, !a.2)]) (ρ (mk [a]) x) = x := by
  have he : mk [(a.1, !a.2)] = (mk [a])⁻¹ := by
    rw [inv_mk]
    rfl
  rw [← Equiv.Perm.mul_apply, ← _root_.map_mul, he, inv_mul_cancel, _root_.map_one]
  rfl

/-- Reduced words move every point exactly their length in the tree. -/
theorem dist_apply_mk (ht : T.IsTree)
    (ha : ∀ x a, T.Adj x (ρ (mk [a]) x))
    (hi : ∀ x, Injective (fun a : α × Bool ↦ ρ (mk [a]) x))
    (x : X) (w : List (α × Bool)) (hw : IsReduced w) :
    T.dist x (ρ (mk w) x) = w.length := by
  induction w using List.twoStepInduction with
  | nil =>
    change T.dist x (ρ 1 x) = 0
    rw [_root_.map_one]
    exact SimpleGraph.dist_self
  | singleton a => exact dist_eq_one_iff_adj.mpr (ha x a)
  | cons_cons a b w ih ih' =>
    obtain ⟨hab, hw'⟩ := isReduced_cons_cons.mp hw
    have h₁ := ih (List.IsChain.tail hw')
    have h₂ := ih' b hw'
    let y := ρ (mk w) x
    let z := ρ (mk (b :: w)) x
    have hy : T.Adj z y := by
      unfold z
      rw [act_cons]
      exact (ha y b).symm
    have hn : y ≠ ρ (mk [a]) z := by
      intro he
      have hb : ρ (mk [(b.1, !b.2)]) z = y := by
        unfold z
        rw [act_cons ρ b w]
        exact act_opposite ρ b y
      have heq : a = (b.1, !b.2) := hi z (he.symm.trans hb.symm)
      subst a
      have h : (!b.2) = b.2 := hab rfl
      exact (Bool.not_eq_self _).mp h
    rw [act_cons, List.length_cons, List.length_cons]
    change T.dist x (ρ (mk [a]) z) = _
    change T.dist x y = _ at h₁
    change T.dist x z = _ at h₂
    rw [List.length_cons] at h₂
    rcases ht.dist_eq_dist_add_one_of_adj x (ha z a) with h | h
    · exact (hn (ht.parent_unique x hy (ha z a) (by omega) (by omega))).elim
    · omega

/-- Extend the forest to a tree to rule out fixed points, including in a
disconnected forest. -/
theorem injective_orbit_of_forest (ht : T.IsAcyclic)
    (ha : ∀ x a, T.Adj x (ρ (mk [a]) x))
    (hi : ∀ x, Injective (fun a : α × Bool ↦ ρ (mk [a]) x))
    (x : X) : Injective (fun g ↦ ρ g x) := by
  classical
  have : Nonempty X := ⟨x⟩
  obtain ⟨D, hle, _, hd⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show T ≤ ⊤ from le_top) ht
  intro a b he
  have h := dist_apply_mk ρ hd (fun y c ↦ hle (ha y c)) hi x (a⁻¹ * b).toWord isReduced_toWord
  have he' : ρ (a⁻¹ * b) x = x := by
    rw [_root_.map_mul, Equiv.Perm.mul_apply, ← show ρ a x = ρ b x from he,
      ← Equiv.Perm.mul_apply, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
    rfl
  rw [mk_toWord, he', SimpleGraph.dist_self] at h
  exact inv_mul_eq_one.mp (toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp h.symm))

/-- Pair labels using a two-colouring. At each vertex the two signs choose opposite
labels in the pair. At the other endpoint of the chosen edge the colours switch. -/
theorem exists_free_action_of_matchings (ht : T.IsAcyclic)
    (m : α × Bool → X → X) (hm : ∀ i, Involutive (m i))
    (hi : ∀ x, Injective (fun i ↦ m i x)) (ha : ∀ i x, T.Adj x (m i x)) :
    ∃ φ : FreeGroup α →* Equiv.Perm X, (∀ x, Injective (fun g ↦ φ g x)) ∧
      ∀ x a, T.Adj x (φ (mk [a]) x) := by
  let c := ht.coloringTwo
  let step := fun (a : α) (b : Bool) (x : X) ↦ m (a, if c x = 0 then b else !b) x
  have back (a : α) (b : Bool) (x : X) : step a (!b) (step a b x) = x := by
    have hc : c x ≠ c (step a b x) := c.valid (ha _ x)
    by_cases h : c x = 0
    · have h' : c (step a b x) ≠ 0 := by omega
      unfold step at h' ⊢
      simp only [h, ↓reduceIte] at h' ⊢
      simp only [h', ↓reduceIte, Bool.not_not]
      exact hm _ x
    · have h' : c (step a b x) = 0 := by omega
      unfold step at h' ⊢
      simp only [h, ↓reduceIte] at h' ⊢
      simp only [h', ↓reduceIte]
      exact hm _ x
  let p : α → Equiv.Perm X := fun a ↦
    ⟨step a true, step a false, back a true, back a false⟩
  let φ := FreeGroup.lift p
  have letter (a : α) (b : Bool) (x : X) : φ (mk [(a, b)]) x = step a b x := by
    cases b <;> simp only [φ, lift_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] <;> rfl
  have adj (x : X) (a : α × Bool) : T.Adj x (φ (mk [a]) x) := by
    obtain ⟨a, b⟩ := a
    rw [letter]
    exact ha _ x
  refine ⟨φ, injective_orbit_of_forest φ ht adj ?_, adj⟩
  rintro x ⟨a, b⟩ ⟨a', b'⟩ he
  dsimp only at he
  rw [letter, letter] at he
  have h := hi x (a₁ := (a, if c x = 0 then b else !b))
    (a₂ := (a', if c x = 0 then b' else !b')) he
  by_cases hx : c x = 0 <;> simpa [hx] using h

end FreeGroup
