/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SchreierBall
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distances in Schreier and Cayley graphs

**Sources.** Vorobets, [§4](https://arxiv.org/pdf/1112.4574#page=10), for paths in
Schreier graphs, and Clara Löh, *Geometric Group Theory*,
[Def. 4.2.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101),
for the word metric. The simple graph forgets labels, duplicate edges and loops.
Inversion turns the left regular action into right steps in the Cayley graph.
-/

@[expose] public section

open SimpleGraph

/-- Add one edge at the starting vertex of a walk, or stay in the smaller ball. -/
theorem SimpleGraph.edist_le_succ_iff {V : Type*} (D : SimpleGraph V) (y x : V) (r : ℕ) :
    D.edist y x ≤ ↑(r + 1 : ℕ) ↔ D.edist y x ≤ r ∨
      ∃ z, D.edist z x ≤ r ∧ D.Adj z y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
    have hlen : p.length ≤ r + 1 := by exact_mod_cast hp.trans_le h
    cases p with
    | nil => simp
    | cons ha p =>
      rw [Walk.length_cons] at hlen
      exact .inr ⟨_, p.edist_le.trans (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hlen)), ha.symm⟩
  · rintro (h | ⟨z, hz, ha⟩)
    · exact h.trans (Nat.cast_le.mpr (Nat.le_succ _))
    · rw [Nat.cast_succ, add_comm]
      exact SimpleGraph.edist_triangle.trans
        (add_le_add (edist_eq_one_iff_adj.mpr ha.symm).le hz)

namespace Group.Generators

variable {G ι X : Type*} [Group G] [MulAction G X] (P : Generators G ι)

/-- Undirected, unlabelled Schreier graph with loops removed. -/
def simpleSchreier (X : Type*) [MulAction G X] : SimpleGraph X :=
  fromRel fun x y ↦ ∃ i, P.val i • x = y

theorem simpleSchreier_adj (x y : X) :
    (P.simpleSchreier X).Adj x y ↔
      x ≠ y ∧ ∃ a : ι × Bool, P.wordProd [a] • x = y := by
  simp only [simpleSchreier, fromRel_adj, Prod.exists, Bool.exists_bool, wordProd_singleton,
    Bool.cond_false, Bool.cond_true, inv_smul_eq_iff, exists_or]
  grind

/-- Closed integer-radius balls agree, even for actions with multiple orbits. -/
theorem mem_schreierBall_iff_edist_le (x y : X) (r : ℕ) :
    y ∈ P.schreierBall x r ↔ (P.simpleSchreier X).edist y x ≤ r := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
    rw [mem_schreierBall_succ, edist_le_succ_iff]
    simp only [ih, simpleSchreier_adj]
    constructor
    · rintro (h | ⟨z, hz, ha⟩)
      · exact .inl h
      · by_cases he : z = y
        · exact .inl (he ▸ hz)
        · exact .inr ⟨z, hz, he, ha⟩
    · rintro (h | ⟨z, hz, _, ha⟩)
      · exact .inl h
      · exact .inr ⟨z, hz, ha⟩

theorem schreierBall_eq_ball (x : X) (r : ℕ) :
    P.schreierBall x r = (P.simpleSchreier X).ball x (r + 1) := by
  ext y
  rw [mem_schreierBall_iff_edist_le, mem_ball, ENat.lt_add_one_iff (ENat.natCast_ne_top r)]

theorem simpleSchreier_reachable (x y : X) :
    (P.simpleSchreier X).Reachable y x ↔ ∃ g : G, g • x = y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    obtain ⟨g, _, he⟩ := P.mem_schreierBall_iff.mp
      ((P.mem_schreierBall_iff_edist_le x y p.length).mpr hp.ge)
    exact ⟨g, he⟩
  · rintro ⟨g, rfl⟩
    have h := (P.mem_schreierBall_iff_edist_le x (g • x) (P.wordLength g)).mp
      (P.mem_schreierBall_iff.mpr ⟨g, le_rfl, rfl⟩)
    exact reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)

/-- Inversion exchanges left Schreier steps and right Cayley steps. -/
def invCayleyIso : P.simpleSchreier G ≃g mulCayley (Set.range P.val) where
  toEquiv := Equiv.inv G
  map_rel_iff' := by
    intro x y
    change (mulCayley (Set.range P.val)).Adj x⁻¹ y⁻¹ ↔ (P.simpleSchreier G).Adj x y
    rw [mulCayley_adj, simpleSchreier, fromRel_adj, ne_eq, inv_inj, inv_inv, inv_inv]
    simp only [Set.mem_range, smul_eq_mul, eq_mul_inv_iff_mul_eq, or_comm]

/-- Right Cayley distance is the length of the left quotient. -/
theorem mulCayley_edist (x y : G) :
    (mulCayley (Set.range P.val)).edist x y = ↑(P.wordLength (x⁻¹ * y)) := by
  have hi := P.invCayleyIso.edist_eq x⁻¹ y⁻¹
  change (mulCayley (Set.range P.val)).edist x⁻¹⁻¹ y⁻¹⁻¹ = _ at hi
  rw [inv_inv, inv_inv] at hi
  rw [hi]
  have h (r : ℕ) : (P.simpleSchreier G).edist x⁻¹ y⁻¹ ≤ r ↔ P.wordLength (x⁻¹ * y) ≤ r := by
    rw [← mem_schreierBall_iff_edist_le, mem_schreierBall_mul_iff, inv_inv]
  have hle := (h _).mpr le_rfl
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
  exact le_antisymm hle ((Nat.cast_le.mpr ((h p.length).mp hp.ge)).trans hp.le)

theorem mulCayley_dist (x y : G) :
    (mulCayley (Set.range P.val)).dist x y = P.wordLength (x⁻¹ * y) := by
  rw [SimpleGraph.dist, P.mulCayley_edist, ENat.toNat_natCast]

theorem mulCayley_connected : (mulCayley (Set.range P.val)).Connected := by
  refine ⟨fun x y ↦ reachable_of_edist_ne_top ?_⟩
  rw [P.mulCayley_edist]
  exact ENat.natCast_ne_top _

end Group.Generators

open Set in
/-- The neighbours of a group element are translates of the first word sphere. -/
theorem Group.Generators.mulCayley_neighborSet {G ι : Type*} [Group G]
    (P : Group.Generators G ι) (x : G) :
    (mulCayley (range P.val)).neighborSet x = (x * ·) '' {g | P.wordLength g = 1} := by
  ext y
  rw [mem_neighborSet, ← dist_eq_one_iff_adj, P.mulCayley_dist]
  constructor
  · exact fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩
  · rintro ⟨g, hg, rfl⟩
    rwa [inv_mul_cancel_left]
