/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Graph
public import GGT.Growth.Integers
public import GGT.Tree.Expansion
import Mathlib.Tactic.FinCases

/-!
# Two vertex orbits on the integer line

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111).
Our example uses a rank-one lattice acting by even translations on the unit-step graph.
The graph is connected, while the Schreier graph of the action has two components.
-/

@[expose] public section

namespace PeriodicLine

open IntLattice Multiplicative MulAction SimpleGraph

/-- Edges join integers one unit apart. -/
def line : SimpleGraph ℤ := Int.unitStep.simpleSchreier ℤ

theorem line_adj (x y : ℤ) : line.Adj x y ↔ 1 + x = y ∨ 1 + y = x := by
  rw [line, Group.Generators.simpleSchreier, SimpleGraph.fromRel_adj]
  change (x ≠ y ∧ ((∃ _ : Unit, 1 + x = y) ∨ ∃ _ : Unit, 1 + y = x)) ↔ _
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨by omega, .inl ⟨(), h⟩⟩
    · exact ⟨by omega, .inr ⟨(), h⟩⟩

theorem connected : line.Connected := by
  refine ⟨fun x y ↦ (Int.unitStep.simpleSchreier_reachable y x).mpr ?_⟩
  exact ⟨ofAdd (x - y), show x - y + y = x by omega⟩

noncomputable instance : line.LocallyFinite := fun x ↦ by
  have h := Int.unitStep.finite_schreierBall x 1
  rw [Int.unitStep.schreierBall_eq_ball] at h
  have hf : (line.neighborSet x).Finite := by
    apply h.subset
    intro y hy
    change y ∈ line.ball x (↑(1 : ℕ) + 1)
    rw [Nat.cast_one, one_add_one_eq_two, ball_two]
    exact Or.inr hy
  exact hf.fintype

/-- The lattice coordinate counts double steps. -/
scoped instance : MulAction (Lattice 1) ℤ where
  smul g x := 2 * g.toAdd 0 + x
  one_smul x := by change 2 * (0 : ℤ) + x = x; omega
  mul_smul g h x := by
    change 2 * (g.toAdd 0 + h.toAdd 0) + x = 2 * g.toAdd 0 + (2 * h.toAdd 0 + x)
    omega

theorem invariant : line.InvariantUnder (Lattice 1) := by
  intro g x y
  rw [line_adj, line_adj]
  simp only [show ∀ z : ℤ, g • z = 2 * g.toAdd 0 + z from fun _ ↦ rfl]
  omega

theorem orbit_iff (x y : ℤ) : x ∈ orbit (Lattice 1) y ↔ x % 2 = y % 2 := by
  constructor
  · rintro ⟨g, rfl⟩
    change (2 * g.toAdd 0 + y) % 2 = y % 2
    omega
  · intro h
    exact ⟨ofAdd (fun _ ↦ (x - y) / 2), show 2 * ((x - y) / 2) + y = x by omega⟩

/-- The two cosets of the even integers label the two orbits. -/
noncomputable def orbitEquiv : Fin 2 ≃ orbitRel.Quotient (Lattice 1) ℤ :=
  Equiv.ofBijective (fun i ↦ Quotient.mk (orbitRel (Lattice 1) ℤ) (i.val : ℤ)) (by
    constructor
    · intro i j h
      have he := (orbit_iff _ _).mp (Quotient.exact h)
      exact Fin.ext (by omega)
    · refine Quotient.ind ?_
      intro x
      refine ⟨⟨(x % 2).toNat, by omega⟩, Quotient.sound ((orbit_iff _ _).mpr ?_)⟩
      dsimp
      omega)

instance : Finite (orbitRel.Quotient (Lattice 1) ℤ) := Finite.of_equiv _ orbitEquiv

instance (x : ℤ) : Finite (stabilizer (Lattice 1) x) := by
  have ht : ∀ g : stabilizer (Lattice 1) x, g.val = 1 := by
    intro g
    have h : 2 * g.val.toAdd 0 + x = x := g.property
    apply toAdd.injective
    funext i
    fin_cases i
    change g.val.toAdd 0 = 0
    omega
  exact Finite.of_injective (fun _ ↦ ()) fun g h _ ↦ Subtype.ext ((ht g).trans (ht h).symm)

/-- The action graph cannot cross between the two orbits. -/
theorem schreier_edist_zero_one : ((cube 1).simpleSchreier ℤ).edist 0 1 = ⊤ := by
  apply edist_eq_top_of_not_reachable
  rw [Group.Generators.simpleSchreier_reachable, ← mem_orbit_iff, orbit_iff]
  decide

/-- The periodic graph theorem applies at every vertex, including the odd ones. -/
theorem linear_growth (x : ℤ) : HasPolynomialGrowthOfDegree (line.ballGrowth x) 1 :=
  polynomialGrowth_of_lattice_action invariant connected x

/-- Independent verification using the original interval computation. -/
theorem exact_count (r : ℕ) : line.ballGrowth 0 r = 2 * r + 1 := by
  rw [SimpleGraph.ballGrowth, line, ← Int.unitStep.schreierBall_eq_ball,
    Int.ncard_unitStep_schreierBall]

/-- An interval has just two outside neighbours, independently of its length. -/
theorem externalBoundary_Icc (a b : ℤ) (hab : a ≤ b) :
    line.externalBoundary (Set.Icc a b) = {a - 1, b + 1} := by
  ext y
  simp only [mem_externalBoundary, Set.mem_Icc, line_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, he⟩, hy⟩
    omega
  · rintro (rfl | rfl)
    · exact ⟨⟨a, ⟨le_rfl, hab⟩, by omega⟩, by omega⟩
    · exact ⟨⟨b, ⟨hab, le_rfl⟩, by omega⟩, by omega⟩

theorem ncard_externalBoundary_Icc (a b : ℤ) (hab : a ≤ b) :
    (line.externalBoundary (Set.Icc a b)).ncard = 2 := by
  rw [externalBoundary_Icc a b hab, Set.ncard_pair (by omega)]

end PeriodicLine
