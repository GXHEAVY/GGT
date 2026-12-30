/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallRelabel
public import GGT.Ends.WallChoice

/-!
# Changing coordinates at infinity

**Source.** Chen, Poulin, Tao and Tserunyan,
[Definition 2.57 and footnote 9](https://arxiv.org/pdf/2308.13010v2#page=18)
use orientations of the intrinsic halfspaces of a median graph.
We compare two given labellings by preserving the actual sectors
and hence the end defined by finite vertex deletions.
-/

@[expose] public section

open Set

namespace SimpleGraph.WallDual.Boundary

variable {V ι κ : Type*} {D : SimpleGraph V} {W : V → Set ι} {U : V → Set κ}

/-- Transfer the selected sides without choosing a bijection of the label types. -/
def changeLabels (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (b : Boundary W) : Boundary U := by
  refine ⟨relabel W U b.val, b.property.1.relabel h k c, ?_⟩
  rintro ⟨x, hx⟩
  exact b.property.2 ⟨x, by
    rw [← relabel_relabel h k c b.property.1, ← hx, relabel_vertex k h c]⟩

def equiv (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected) :
    Boundary W ≃ Boundary U where
  toFun := changeLabels h k c
  invFun := changeLabels k h c
  left_inv b := Subtype.ext (relabel_relabel h k c b.property.1)
  right_inv b := Subtype.ext (relabel_relabel k h c b.property.1)

theorem chosen_equiv (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (b : Boundary W) : chosen U (equiv h k c b).val = chosen W b.val :=
  chosen_relabel h k c b.property.1

theorem equiv_eq_iff (h : D.IsWallMap W) (k : D.IsWallMap U) (c : D.Connected)
    (b : Boundary W) (d : Boundary U) :
    equiv h k c b = d ↔ chosen U d.val = chosen W b.val := by
  constructor
  · rintro rfl
    exact chosen_equiv h k c b
  · intro he
    exact Subtype.ext (d.property.1.eq_of_chosen_subset c.nonempty
      ((chosen_equiv h k c b).trans he.symm).subset)

theorem equiv_trans {μ : Type*} {R : V → Set μ} (h : D.IsWallMap W)
    (k : D.IsWallMap U) (l : D.IsWallMap R) (c : D.Connected) (b : Boundary W) :
    equiv k l c (equiv h k c b) = equiv h l c b :=
  Subtype.ext (relabel_trans h k c b.property.1 R)

private theorem sector_insert (b : Boundary W) (i : ι) (F : Finset ι) [DecidableEq ι] :
    b.sector (insert i F) = side W b.val i ∩ b.sector F := by
  ext x
  simp [sector]

theorem sector_of_chosen_subset {b : Boundary W} {d : Boundary U}
    (hs : chosen W b.val ⊆ chosen U d.val) (F : Finset ι) :
    ∃ G, d.sector G = b.sector F := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_⟩
    simp [sector]
  | @insert i F _ ih =>
    obtain ⟨G, hg⟩ := ih
    rw [sector_insert, ← hg]
    rcases hs (side_mem_chosen W b.val i) with he | ⟨j, hj⟩
    · exact ⟨G, by rw [he, univ_inter]⟩
    · exact ⟨insert j G, by rw [sector_insert, hj]⟩

theorem toEnd_equiv (h : D.IsWallMap W) (k : D.IsWallMap U) (g : D.IsMedianGraph)
    (b : Boundary W) : (equiv h k g.connected b).toEnd k g = b.toEnd h g := by
  apply toEnd_eq
  intro K
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨G, hg⟩ := sector_of_chosen_subset (chosen_equiv h k g.connected b).symm.subset F
  exact ⟨G, hg.symm ▸ hf⟩

end SimpleGraph.WallDual.Boundary
