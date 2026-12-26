/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Graph
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# The metric on the geometric realisation of a graph

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.3.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=108).
A point is described by two endpoints and its two distances to them. A repeated
endpoint represents a vertex even if there are no edges. We allow the empty
graph by using preconnectedness. We minimise over the four routes via vertices
and any direct route along the same edge, with either orientation.
-/

@[expose] public section

noncomputable section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- Real distance between vertices, including for the empty graph. -/
def vertexDist (D : SimpleGraph V) (x y : V) : ℝ := D.dist x y

@[simp] theorem vertexDist_self (D : SimpleGraph V) (x : V) : D.vertexDist x x = 0 := by
  simp [vertexDist]

theorem vertexDist_comm (D : SimpleGraph V) (x y : V) :
    D.vertexDist x y = D.vertexDist y x := by
  unfold vertexDist
  rw [SimpleGraph.dist_comm]

theorem vertexDist_nonneg (D : SimpleGraph V) (x y : V) : 0 ≤ D.vertexDist x y :=
  Nat.cast_nonneg _

theorem Preconnected.vertexDist_triangle (c : D.Preconnected) (x y z : V) :
    D.vertexDist x z ≤ D.vertexDist x y + D.vertexDist y z := by
  unfold vertexDist
  exact_mod_cast (c x y).dist_triangle_left z

/-- An interval parameter, recording both distances to avoid choosing orientations. -/
structure EdgePoint (c : D.Preconnected) where
  v : Bool → V
  leg : Bool → ℝ
  nonneg : ∀ i, 0 ≤ leg i
  length_eq : leg false + leg true = D.vertexDist (v false) (v true)
  short : D.vertexDist (v false) (v true) ≤ 1

namespace EdgePoint

variable {c : D.Preconnected} (p q r : EdgePoint c)

theorem leg_sum (e : Equiv.Perm Bool) :
    p.leg (e false) + p.leg (e true) = D.vertexDist (p.v (e false)) (p.v (e true)) := by
  have hne := e.injective.ne (by decide : false ≠ true)
  cases a : e false <;> cases b : e true <;> simp [a, b] at hne
  · exact p.length_eq
  · rw [vertexDist_comm, add_comm]; exact p.length_eq

theorem span (i j : Bool) : D.vertexDist (p.v i) (p.v j) ≤ p.leg i + p.leg j := by
  cases i <;> cases j
  · rw [vertexDist_self]; exact add_nonneg (p.nonneg _) (p.nonneg _)
  · exact p.length_eq.ge
  · rw [vertexDist_comm, add_comm]; exact p.length_eq.ge
  · rw [vertexDist_self]; exact add_nonneg (p.nonneg _) (p.nonneg _)

theorem leg_le (i : Bool) : p.leg i ≤ 1 := by
  cases i <;> linarith [p.nonneg false, p.nonneg true, p.length_eq, p.short]

/-- A direct segment records how the two labellings of its edge correspond. -/
def Direct (d : ℝ) : Prop :=
  ∃ e : Equiv.Perm Bool, (∀ i, p.v i = q.v (e i)) ∧ ∀ i, |p.leg i - q.leg (e i)| = d

def via (i j : Bool) : ℝ := p.leg i + D.vertexDist (p.v i) (q.v j) + q.leg j

def Cost (d : ℝ) : Prop := p.Direct q d ∨ ∃ i j, d = p.via q i j

theorem exists_minimum : ∃ d, p.Cost q d ∧ ∀ t, p.Cost q t → d ≤ t := by
  let S := {d | p.Cost q d}
  have hs : S.Finite := by
    have hf := (Set.finite_range fun j ↦ |p.leg false - q.leg j|).union
      (Set.finite_range fun ij : Bool × Bool ↦ p.via q ij.1 ij.2)
    refine hf.subset ?_
    rintro t (⟨e, _, hd⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨_, hd false⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  let : Finite S := hs
  let : Nonempty S := ⟨⟨_, Or.inr ⟨false, false, rfl⟩⟩⟩
  obtain ⟨d, hd⟩ := Finite.exists_min (fun t : S ↦ t.val)
  exact ⟨d.val, d.property, fun t ht ↦ hd ⟨t, ht⟩⟩

def distance : ℝ := (p.exists_minimum q).choose

theorem cost_distance : p.Cost q (p.distance q) := (p.exists_minimum q).choose_spec.1

variable {p q r} {d t : ℝ}

theorem Cost.bound (h : p.Cost q d) : p.distance q ≤ d :=
  (p.exists_minimum q).choose_spec.2 d h

theorem Cost.symm (h : p.Cost q d) : q.Cost p d := by
  rcases h with ⟨e, hv, hd⟩ | ⟨i, j, rfl⟩
  · refine Or.inl ⟨e.symm, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa using (hv (e.symm j)).symm
    · rw [abs_sub_comm]
      simpa using hd (e.symm j)
  · refine Or.inr ⟨j, i, ?_⟩
    unfold via
    rw [vertexDist_comm]
    linarith

theorem Cost.nonneg (h : p.Cost q d) : 0 ≤ d := by
  rcases h with ⟨_, _, hd⟩ | ⟨i, j, rfl⟩
  · rw [← hd false]; exact abs_nonneg _
  · exact add_nonneg (add_nonneg (p.nonneg _) (D.vertexDist_nonneg _ _)) (q.nonneg _)

theorem distance_comm : p.distance q = q.distance p :=
  le_antisymm (q.cost_distance p).symm.bound (p.cost_distance q).symm.bound

theorem Direct.triangle (h : p.Direct q d) (k : q.Cost r t) : p.distance r ≤ d + t := by
  obtain ⟨e, hv, hd⟩ := h
  rcases k with ⟨f, hw, ht⟩ | ⟨i, j, rfl⟩
  · let l := e.trans f
    have he (i) : |p.leg i - r.leg (l i)| = |p.leg false - r.leg (l false)| := by
      cases i
      · rfl
      have hl := r.leg_sum l
      have hh (i) : p.v i = r.v (l i) := (hv i).trans (hw _)
      rw [← hh, ← hh, ← p.length_eq] at hl
      rw [abs_sub_comm, show r.leg (l true) - p.leg true =
        p.leg false - r.leg (l false) by linarith]
    refine (Cost.bound (p := p) (q := r) (Or.inl ⟨l, fun i ↦ (hv i).trans (hw _), he⟩)).trans ?_
    rw [← hd false, ← ht (e false)]
    exact abs_sub_le _ _ _
  · refine (Cost.bound (p := p) (q := r) (Or.inr ⟨e.symm i, j, rfl⟩)).trans ?_
    have hi := hd (e.symm i)
    rw [Equiv.apply_symm_apply] at hi
    unfold via
    rw [hv, Equiv.apply_symm_apply]
    linarith [(le_abs_self _).trans_eq hi]

theorem Cost.triangle (h : p.Cost q d) (k : q.Cost r t) : p.distance r ≤ d + t := by
  rcases h with h | ⟨i, j, rfl⟩
  · exact h.triangle k
  rcases k.symm with h | ⟨a, b, rfl⟩
  · rw [distance_comm, add_comm]
    exact h.triangle (Cost.symm (Or.inr ⟨i, j, rfl⟩))
  refine (Cost.bound (p := p) (q := r) (Or.inr ⟨i, a, rfl⟩)).trans ?_
  unfold via
  linarith only [c.vertexDist_triangle (p.v i) (q.v j) (r.v a),
    c.vertexDist_triangle (q.v j) (q.v b) (r.v a), q.span j b,
    D.vertexDist_comm (r.v a) (q.v b)]

instance : PseudoMetricSpace (EdgePoint c) where
  dist := distance
  dist_self p := le_antisymm
    (Cost.bound (Or.inl ⟨Equiv.refl _, fun _ ↦ rfl, fun i ↦ by simp⟩))
    (p.cost_distance p).nonneg
  dist_comm _ _ := distance_comm
  dist_triangle p q r := (p.cost_distance q).triangle (q.cost_distance r)

end EdgePoint

/-- Gluing interval labels exactly at distance zero. -/
abbrev Realisation (c : D.Preconnected) := SeparationQuotient (EdgePoint c)

end SimpleGraph
