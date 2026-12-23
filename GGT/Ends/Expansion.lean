/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Hopf
public import GGT.Ends.Packing

/-!
# Expansion from three ends

**Source.** Lyons and Peres, *Probability on Trees and Networks*,
[Exercise 7.3 and proof of Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf).
A translated cut supplies branching inside a ball of fixed radius around
each vertex. The packing estimate then bounds every finite vertex boundary.
-/

public section

open Set Opposite SimpleGraph

namespace SimpleGraph.InvariantUnder

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
    (ha : D.InvariantUnder G) (c : D.Connected) [D.LocallyFinite]
    [Finite (MulAction.orbitRel.Quotient G V)]

include ha c

/-- One radius works for every centre, even if vertices lie in different orbits. -/
theorem exists_branching_radius {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ r : ℕ, ∀ x, D.SeparatesThree {y | D.dist y x ≤ r} := by
  classical
  obtain ⟨K, ⟨o, _⟩, h₁, h₂, h₃⟩ := exists_three_components hab had hbd
  obtain ⟨R, hR⟩ := ha.exists_radius o
  obtain ⟨r, hr⟩ := (K.finite_toSet.image fun z ↦ D.dist z o).bddAbove
  refine ⟨r + R, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR x
  let L := K.image (g • ·)
  have he : ∀ z, g • z ∈ L ↔ z ∈ K := by simp [L, Finset.mem_image]
  obtain ⟨f, hf⟩ := ha.exists_translate_ends c g he
  let B := (c.finite_closedBall x (r + R)).toFinset
  have hsub : L ⊆ B := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    apply (c.finite_closedBall x _).mem_toFinset.mpr
    apply c.dist_triangle (v := g • o) |>.trans
    rw [ha.dist_smul]
    exact Nat.add_le_add (hr (mem_image_of_mem _ hz)) hg
  have sep (e u : D.end) (h : e.val (op K) ≠ u.val (op K)) :
      (f e).val (op B) ≠ (f u).val (op B) :=
    fun eq ↦ h (hf e u (end_eq_of_subset hsub eq))
  rw [← show (B : Set V) = {y | D.dist y x ≤ r + R} from (c.finite_closedBall x _).coe_toFinset]
  exact ⟨_, _, _, sep a b h₁, sep a d h₂, sep b d h₃, end_component_infinite _ _,
    end_component_infinite _ _, end_component_infinite _ _⟩

/-- Every connected locally finite quasi-transitive graph with three distinct
ends has a uniform positive lower bound on external vertex expansion. -/
theorem expansion_of_three_ends {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ k : ℕ, 0 < k ∧ ∀ s : Finset V, s.card ≤ (D.externalBoundary s).ncard * k := by
  obtain ⟨o⟩ := c.nonempty
  obtain ⟨R, hR⟩ := ha.exists_radius o
  obtain ⟨r, hr⟩ := ha.exists_branching_radius c hab had hbd
  have h := (ncard_pos (c.finite_closedBall o (r + r + R))).mpr ⟨o, by simp⟩
  exact ⟨_, Nat.mul_pos (by decide : 0 < 2) h,
    c.expansion_of_branching_balls hr (ha.uniform_ball_bound c o hR _)⟩

end SimpleGraph.InvariantUnder

/-- This expansion estimate holds in every finite generating family.
The constant is allowed to depend on that family. -/
theorem Group.Generators.expansion_of_infinite_ends {G ι : Type*} [Group G]
    (P : Group.Generators G ι) [Finite ι] [Infinite (mulCayley (range P.val)).end] :
    ∃ k : ℕ, 0 < k ∧ ∀ s : Finset G,
      s.card ≤ ((mulCayley (range P.val)).externalBoundary s).ncard * k := by
  classical
  let D := mulCayley (range P.val)
  let := P.mulCayley_locallyFinite
  have ha : D.InvariantUnder G := fun _ _ _ ↦ mulCayley_adj_mul_iff_right
  have := (MulAction.pretransitive_iff_subsingleton_quotient G G).mp inferInstance
  obtain ⟨a, b, hab⟩ := exists_pair_ne D.end
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({a, b} : Finset D.end)
  have hd' : d ≠ a ∧ d ≠ b := by simpa using hd
  exact ha.expansion_of_three_ends P.mulCayley_connected hab hd'.1.symm hd'.2.symm
