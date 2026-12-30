/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallMedian
public import GGT.Graph.BreadthFirst
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.Finset.SymmDiff

/-!
# An intersection test at one vertex

**Sources.** [Dos Santos, Hohlweg and Trufanov, §3.1, equation (2) and
Proposition 3.11](https://arxiv.org/pdf/2604.18822#page=9) use left translation
and medians rooted at the identity. We combine transitivity with
[hypercube majority](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4)
for any exact coordinates based at the empty set.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}

/-- The automorphisms need not permute the supplied coordinates. -/
theorem IsWallMap.median_iff_inter (h : D.IsWallMap W) (c : D.Connected)
    {o : V} (ho : W o = ∅) (trans : ∀ z, ∃ f : D ≃g D, f o = z) :
    D.IsMedianGraph ↔ ∀ x y, W x ∩ W y ∈ range W := by
  constructor
  · intro g x y
    simpa [wallMajority, ho] using (h.isMedianGraph_iff c).mp g x y o
  · intro closed
    refine ⟨c, fun x y z ↦ ?_⟩
    obtain ⟨f, rfl⟩ := trans z
    obtain ⟨m, hm⟩ := closed (f.symm x) (f.symm y)
    have h₁ : D.IsMedianVertex (f.symm x) (f.symm y) o m := by
      rw [h.isMedianVertex_iff c]
      simp [wallMajority, ho, hm]
    have h₂ : D.IsMedianVertex x y (f o) (f m) := by
      have map (u v : V) (hu : m ∈ D.vertexInterval u v) :
          f m ∈ D.vertexInterval (f u) (f v) := by
        simpa only [c.mem_vertexInterval, f.dist_eq] using hu
      simpa [IsMedianVertex] using And.intro (map _ _ h₁.1)
        (And.intro (map _ _ h₁.2.1) (map _ _ h₁.2.2))
    exact ⟨_, h₂, fun _ hn ↦ h.median_unique c hn h₂⟩

variable {G : Type*} [Group G] {S : Set G}

theorem IsWallMap.cayley_median_iff_inter {F : G → Set ι}
    (h : (mulCayley S).IsWallMap F) (c : (mulCayley S).Connected) (he : F 1 = ∅) :
    (mulCayley S).IsMedianGraph ↔ ∀ x y, F x ∩ F y ∈ range F := by
  apply h.median_iff_inter c he
  intro z
  exact ⟨{ toEquiv := Equiv.mulLeft z
           map_rel_iff' := mulCayley_adj_mul_iff_right }, mul_one z⟩

/-- Given a finite code table, check all ordered pairs for a row equal to their intersection. -/
def interTest [Fintype V] [DecidableEq ι] (f : V → Finset ι) : Bool :=
  decide (∀ x y, ∃ m, f m = f x ∩ f y)

theorem interTest_iff [Fintype V] [DecidableEq ι] (f : V → Finset ι) :
    interTest f = true ↔ ∀ x y, (f x : Set ι) ∩ ↑(f y) ∈ range (fun v ↦ (f v : Set ι)) := by
  simp only [interTest, decide_eq_true_eq, mem_range, ← Finset.coe_inter, Finset.coe_inj]

theorem interTest_cayley [Fintype G] [DecidableEq ι] (f : G → Finset ι)
    (h : (mulCayley S).IsWallMap (fun v ↦ (f v : Set ι)))
    (c : (mulCayley S).Connected) (he : f 1 = ∅) :
    interTest f = true ↔ (mulCayley S).IsMedianGraph := by
  rw [interTest_iff, h.cayley_median_iff_inter c (by simp [he])]

/-- Certify both connectivity and the wall promise using exact breadth-first layers. -/
theorem walls_of_layers [Nonempty V] [DecidableEq V] [DecidableEq ι]
    (f : V → Finset ι) (next : V → Finset V) (hn : ∀ x y, y ∈ next x ↔ D.Adj x y)
    (hl : ∀ x y, x ∈ bfsLayer next y (f x ∆ f y).card) :
    D.Connected ∧ D.IsWallMap (fun v ↦ (f v : Set ι)) := by
  have hd (x y : V) := (mem_bfsLayer hn).mp (hl x y)
  have c : D.Connected :=
    ⟨fun x y ↦ reachable_of_edist_ne_top (by rw [hd]; simp)⟩
  refine ⟨c, c.isWallMap_iff.mpr fun x y ↦ ?_⟩
  unfold dist
  rw [hd, ENat.toNat_natCast, ← Finset.coe_symmDiff, ncard_coe_finset]

end SimpleGraph
