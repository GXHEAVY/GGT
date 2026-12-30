/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.HoneycombShell
public import GGT.Metric.RipsClique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Rips faces in the honeycomb

**Sources.** Jacko and Jendrol’,
[Theorem 1.1(i–ii)](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=2),
give the distance chromatic numbers at one and two. We use the
[Graf and Porta cell convention, equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
and [Eppstein's two layers, §2](https://arxiv.org/pdf/0807.2218#page=2)
to verify a parity colouring. We compare clique sizes with Rips faces.
-/

@[expose] public section

open SimpleGraph

namespace Honeycomb

/-- A convenient name for the graph Rips faces, using the net distance. -/
noncomputable def faces (r : ℕ) :=
  let := axisSteps.connected.vertexMetric
  Metric.ripsComplex Site r

theorem mem_faces (r : ℕ) (s : Finset Site) :
    s ∈ faces r ↔ s.Nonempty ∧ (net.graph.stepGraph r).IsClique s :=
  axisSteps.connected.mem_ripsComplex_iff_clique r s

/-- Site type alone separates adjacent vertices. -/
def oneColoring : (net.graph.stepGraph 1).Coloring Bool :=
  Coloring.mk Prod.fst (by
    rintro ⟨_ | _, i, j⟩ ⟨_ | _, k, l⟩ ⟨hne, _, hd⟩ h <;>
      simp [dist, taxi, Fin.sum_univ_three, coords] at hd <;>
      simp at hne h <;> omega)

/-- The residue of an integer modulo two. -/
def parity (i : ℤ) : Fin 2 := ⟨(i % 2).toNat, by omega⟩

/-- Shift both parities by one on the second site type. -/
def shade (p : Site) : Fin 2 × Fin 2 :=
  let t : ℤ := if p.1 then 1 else 0
  (parity (p.2.1 + t), parity (p.2.2 + t))

theorem shade_ne {p q : Site} (h : (net.graph.stepGraph 2).Adj p q) : shade p ≠ shade q := by
  rcases h with ⟨hne, _, hd⟩
  intro he
  rcases p with ⟨_ | _, i, j⟩ <;> rcases q with ⟨_ | _, k, l⟩ <;>
    simp [dist, taxi, Fin.sum_univ_three, coords] at hd <;>
    simp [shade, parity, Fin.ext_iff] at he <;> simp at hne <;> omega

def twoColoring : (net.graph.stepGraph 2).Coloring (Fin 2 × Fin 2) :=
  Coloring.mk shade shade_ne

/-- The centre and its three neighbours. -/
def starAt (p : Site) := insert p (net.shell p 1)

theorem starAt_card (p : Site) : (starAt p).card = 4 := by
  have hn : p ∉ net.shell p 1 := by simp [net.mem_shell]
  rw [starAt, Finset.card_insert_of_notMem hn, shell_card p Nat.one_pos]

theorem starAt_face (p : Site) : starAt p ∈ faces 2 := by
  have near (x : Site) (hx : x ∈ starAt p) : net.graph.dist x p ≤ 1 := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    rw [net.mem_shell, Nat.cast_one, edist_eq_one_iff_adj] at hx
    exact (dist_eq_one_iff_adj.mpr hx.symm).le
  refine (mem_faces _ _).mpr ⟨Finset.insert_nonempty _ _, fun x hx y hy hne ↦
    ⟨hne, axisSteps.connected _ _, ?_⟩⟩
  exact axisSteps.connected.dist_triangle.trans
    (Nat.add_le_add (near x hx) (dist_comm.trans_le (near y hy)))

theorem edge_face (p q : Site) (h : net.graph.Adj p q) : ({p, q} : Finset Site) ∈ faces 1 := by
  refine (mem_faces _ _).mpr ⟨by simp, ?_⟩
  intro x hx y hy hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact net.graph.le_stepGraph Nat.one_pos h
  · exact net.graph.le_stepGraph Nat.one_pos h.symm
  · exact (hne rfl).elim

theorem card_le_at_one {s : Finset Site} (h : s ∈ faces 1) : s.card ≤ 2 := by
  simpa using ((mem_faces _ _).mp h).2.card_le_of_coloring oneColoring

theorem card_le_at_two {s : Finset Site} (h : s ∈ faces 2) : s.card ≤ 4 := by
  simpa using ((mem_faces _ _).mp h).2.card_le_of_coloring twoColoring

theorem chromatic_one : (net.graph.stepGraph 1).chromaticNumber = 2 := by
  have ha : net.graph.Adj origin (true, (0, 0)) := by
    change origin ≠ (true, (0, 0)) ∧ (true, (0, 0) - origin.2) ∈ net.moves origin.1
    decide
  apply le_antisymm
  · simpa using oneColoring.colorable.chromaticNumber_le
  · simpa [ha.ne] using ((mem_faces _ _).mp (edge_face _ _ ha)).2.card_le_chromaticNumber

theorem chromatic_two : (net.graph.stepGraph 2).chromaticNumber = 4 := by
  apply le_antisymm
  · simpa using twoColoring.colorable.chromaticNumber_le
  · simpa [starAt_card] using
      ((mem_faces _ _).mp (starAt_face origin)).2.card_le_chromaticNumber

end Honeycomb
