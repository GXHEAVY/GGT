/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Line
import Mathlib.Algebra.Ring.Periodic

/-!
# Classification of tree automorphisms

**Source.** Figà-Talamanca and Nebbia, *Harmonic Analysis and Representation Theory
for Groups Acting on Homogeneous Trees*,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7).
We retain edge inversions as a separate case. No degree bounds are needed.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- The automorphism interchanges the two endpoints of some edge. -/
def InvertsEdge (g : D ≃g D) : Prop := ∃ x, D.Adj x (g x) ∧ g (g x) = x

/-- The line is oriented so that the translation step is positive. -/
def TranslatesLine (g : D ≃g D) (l : ℤ → V) (m : ℕ) : Prop :=
  D.IsGeodesicLine l ∧ 0 < m ∧ ∀ i : ℤ, g (l i) = l (i + m)

namespace IsTree

private theorem extend_segment (g : D ≃g D) {x : V} (p : D.Walk x (g x))
    (h : 0 < p.length) :
    ∃ l : ℤ → V, (∀ i : ℤ, g (l i) = l (i + p.length)) ∧
      ∀ i : ℕ, i ≤ p.length → l i = p.getVert i := by
  let m : ℤ := p.length
  have hm : 0 < m := by unfold m; exact_mod_cast h
  let f : Equiv.Perm V := g.toEquiv
  let l (i : ℤ) := (f ^ (i / m)) (p.getVert (i % m).toNat)
  have shift (i : ℤ) : g (l i) = l (i + m) := by
    have e : (i + m) / m = 1 + i / m := by
      rw [add_comm i m, Int.add_ediv_of_dvd_left (dvd_refl _), Int.ediv_self hm.ne']
    unfold l
    rw [Int.add_emod_right, e, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rfl
  refine ⟨l, shift, fun i hi ↦ ?_⟩
  rcases hi.eq_or_lt with rfl | hi
  · rw [p.getVert_length]
    change l m = _
    have e := shift 0
    rw [zero_add] at e
    rw [← e]
    simp [l]
  · have hi' : (i : ℤ) < m := by unfold m; exact_mod_cast hi
    simp [l, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) hi',
      Int.emod_eq_of_lt (Int.natCast_nonneg i) hi']

private theorem repeat_period {P : ℤ → Prop} {m : ℕ} (hm : 0 < m)
    (h : ∀ i, P i ↔ P (i + m)) (hp : ∀ i : ℕ, i < m → P i) (i : ℤ) : P i := by
  have period : Function.Periodic P m := fun k ↦ propext (h k).symm
  have he := Int.emod_add_mul_ediv i m
  rw [mul_comm] at he
  have h₁ := Int.emod_nonneg i (show (m : ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos i (show (0 : ℤ) < m by omega)
  have eq := period.int_mul (i / m) (i % m)
  rw [Int.cast_id, he] at eq
  rw [eq, ← Int.toNat_of_nonneg h₁]
  exact hp _ (by omega)

variable (t : D.IsTree)
include t

/-- Repeat a shortest segment whose translates meet without backtracking. -/
theorem translatesLine_of_segment {g : D ≃g D} {x : V} {p : D.Walk x (g x)}
    (hp : p.IsPath) (h : 0 < p.length)
    (hj : p.getVert (p.length - 1) ≠ g (p.getVert 1)) :
    ∃ l, TranslatesLine g l p.length ∧ l 0 = x := by
  obtain ⟨l, hs, hl⟩ := extend_segment g p h
  have ha (i : ℤ) : D.Adj (l i) (l (i + 1)) := by
    refine repeat_period (P := fun j ↦ D.Adj (l j) (l (j + 1))) h ?_ ?_ i
    · intro j
      rw [show j + p.length + 1 = j + 1 + p.length by omega, ← hs, ← hs, g.map_adj_iff]
    · intro k hk
      rw [← Nat.cast_succ, hl _ hk.le, hl _ hk]
      exact p.adj_getVert_succ hk
  have hb (i : ℤ) : l i ≠ l (i + 2) := by
    refine repeat_period (P := fun j ↦ l j ≠ l (j + 2)) h ?_ ?_ i
    · intro j
      rw [show j + p.length + 2 = j + 2 + p.length by omega, ← hs, ← hs, g.injective.ne_iff]
    · intro k hk
      rw [hl _ hk.le]
      by_cases e : k + 2 ≤ p.length
      · rw [show (k : ℤ) + 2 = ↑(k + 2) by omega, hl _ e]
        exact fun he ↦ (show k ≠ k + 2 by omega)
          (hp.getVert_injOn (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr e) he)
      · rw [show (k : ℤ) + 2 = 1 + ↑p.length by omega, ← hs,
          show (1 : ℤ) = ↑(1 : ℕ) by simp, hl 1 h, show k = p.length - 1 by omega]
        exact hj
  exact ⟨l, ⟨t.isGeodesicLine ha hb, h, hs⟩, by simpa using hl 0 (Nat.zero_le _)⟩

/-- A two-edge segment can be repeated when its start and middle vertex both move. -/
theorem translatesLine_of_two_steps {g : D ≃g D} {x y : V} (ha : D.Adj x y)
    (hb : D.Adj y (g x)) (hx : x ≠ g x) (hy : y ≠ g y) :
    ∃ l, TranslatesLine g l 2 ∧ l 0 = x := by
  let p := Walk.cons ha (Walk.cons hb Walk.nil)
  have hp : p.IsPath := by
    simp [p, Walk.isPath_def, ha.ne, hb.ne, hx]
  exact t.translatesLine_of_segment hp (by change 0 < 2; decide) hy

/-- Starting at a minimum of the displacement, the only possible reversal is an inversion. -/
theorem automorphism_cases (g : D ≃g D) :
    (∃ x, g x = x) ∨ InvertsEdge g ∨ ∃ l m, TranslatesLine g l m ∧
      ∀ v, m ≤ D.dist v (g v) := by
  classical
  obtain ⟨a⟩ := t.connected.nonempty
  have hex : ∃ n, ∃ x, D.dist x (g x) = n := ⟨_, a, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  obtain ⟨p, hp, he⟩ := t.connected.exists_path_of_dist x (g x)
  have hmin (y : V) : p.length ≤ D.dist y (g y) := by
    rw [he, hx]
    exact Nat.find_min' hex ⟨y, rfl⟩
  by_cases hz : p.length = 0
  · exact .inl ⟨x, (t.connected.dist_eq_zero_iff.mp (he.symm.trans hz)).symm⟩
  by_cases hj : p.getVert (p.length - 1) = g (p.getVert 1)
  · have hone : p.length = 1 := by
      by_contra hn
      have h := dist_le ((p.take (p.length - 1)).drop 1)
      rw [Walk.drop_length, Walk.take_length, Walk.take_getVert,
        Nat.min_eq_right (show 1 ≤ p.length - 1 by omega)] at h
      have := hmin (p.getVert 1)
      rw [← hj] at this
      omega
    have h₁ : p.getVert 1 = g x := hone ▸ p.getVert_length
    rw [hone, h₁] at hj
    exact .inr (.inl ⟨x, dist_eq_one_iff_adj.mp (he.symm.trans hone), by simpa using hj.symm⟩)
  obtain ⟨l, hl, _⟩ := t.translatesLine_of_segment hp (Nat.pos_of_ne_zero hz) hj
  exact .inr (.inr ⟨l, p.length, hl, hmin⟩)

end IsTree
end SimpleGraph
