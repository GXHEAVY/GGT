/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RootedMedian
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The two limits of a rooted intersection test

**Sources.** [Imrich, Klavžar and Mulder, Theorem 2.2](https://faculty.washington.edu/moishe/branko/MR/Maximal%20simplicial%20arrangements/Simplicial%20Arrangements/Imrich.Klavzar.pdf#page=3)
gives the punctured cube by taking the input graph to be a triangle.
Compare [Cashen, Exercise 1.3.5](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179)
for a bipartite obstruction. We check the dihedral six-cycle and the
seven-vertex punctured cube with explicit breadth-first layers.
-/

@[expose] public section

open SimpleGraph DihedralGroup
open scoped symmDiff

namespace DihedralHexagon

def generators : Set (DihedralGroup 3) := {sr 0, sr 1}

def code : DihedralGroup 3 → Finset (Fin 3)
  | r i => match i.val with
    | 0 => ∅
    | 1 => {0, 1}
    | _ => {1, 2}
  | sr i => match i.val with
    | 0 => {0}
    | 1 => {2}
    | _ => {0, 1, 2}

def next (x : DihedralGroup 3) : Finset (DihedralGroup 3) := {x * sr 0, x * sr 1}

theorem certified : (mulCayley generators).Connected ∧
    (mulCayley generators).IsWallMap (fun x ↦ (code x : Set (Fin 3))) := by
  apply walls_of_layers code next
  · unfold generators
    decide +kernel
  · decide +kernel

theorem not_median : ¬ (mulCayley generators).IsMedianGraph :=
  mt (interTest_cayley code certified.2 certified.1 (by decide +kernel)).mpr (by decide +kernel)

end DihedralHexagon

namespace PuncturedCube

def code (x : Fin 7) : Finset (Fin 3) :=
  match x.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {0, 1}
  | 5 => {0, 2}
  | _ => {1, 2}

def graph : SimpleGraph (Fin 7) where
  Adj x y := (code x ∆ code y).card = 1
  symm := ⟨by intro x y; rw [symmDiff_comm]; exact id⟩
  loopless := ⟨by intro a; simp⟩

def next (x : Fin 7) : Finset (Fin 7) :=
  match x.val with
  | 0 => {1, 2, 3}
  | 1 => {0, 4, 5}
  | 2 => {0, 4, 6}
  | 3 => {0, 5, 6}
  | 4 => {1, 2}
  | 5 => {1, 3}
  | _ => {2, 3}

theorem certified : graph.Connected ∧ graph.IsWallMap (fun x ↦ (code x : Set (Fin 3))) := by
  apply walls_of_layers code next
  · change ∀ x y, y ∈ next x ↔ (code x ∆ code y).card = 1
    decide +kernel
  · decide +kernel

theorem closed : interTest code = true := by decide +kernel

theorem not_median : ¬ graph.IsMedianGraph := by
  intro g
  obtain ⟨v, hv⟩ := (certified.2.isMedianGraph_iff certified.1).mp g 4 5 6
  have he : wallMajority (code 4 : Set (Fin 3)) ↑(code 5) ↑(code 6) = Set.univ := by
    ext i
    fin_cases i <;> simp [wallMajority, code]
  rw [he] at hv
  have hf : code v = Finset.univ := Finset.coe_injective (by simpa using hv)
  exact (by decide +kernel : ∀ i, code i ≠ Finset.univ) v hf

theorem not_transitive : ¬ ∀ z, ∃ f : graph ≃g graph, f 0 = z := by
  intro h
  exact not_median ((certified.2.median_iff_inter certified.1 (o := 0)
    (by simp [code]) h).mpr ((interTest_iff code).mp closed))

end PuncturedCube
