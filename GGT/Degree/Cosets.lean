/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Sheets
public import Mathlib.GroupTheory.Index

/-!
# Cosets of the induced image

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144).
The cosets in the index calculation label disjoint open parts of the source
over a simply connected neighbourhood of the image of the basepoint.
-/

@[expose] public section

namespace AlexanderSpanier

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X, Y)) (b : X)

/-- Cosets of the induced image. -/
abbrev Labels := FundamentalGroup Y (f b) ⧸ (FundamentalGroup.map f b).range

/-- The part of the source with the specified label. -/
def part (U : Set Y) (i : Labels f b) (x : X) : Prop :=
  Sheet f (FundamentalGroup.toPath i.out) U x

variable {f b} {U : Set Y} {x : X}

theorem Sheet.prepend {g : FundamentalGroup Y (f b)} (h : Sheet f g.toPath U x)
    (k : FundamentalGroup X b) : Sheet f (g * FundamentalGroup.map f b k).toPath U x := by
  obtain ⟨a, p, hp, he⟩ := h
  obtain ⟨l, hl⟩ := mk_surjective k.toPath
  refine ⟨l.trans a, p, hp, ?_⟩
  change _ = (k.toPath.map f).trans g.toPath
  rw [Path.map_trans, mk_trans, trans_assoc, he, mk_map, hl]

theorem part_exists [PathConnectedSpace X] (hu : IsPathConnected U) (hb : f b ∈ U)
    (hx : f x ∈ U) : ∃ i, part f b U i x := by
  let a := PathConnectedSpace.somePath b x
  obtain ⟨p, hp⟩ := hu.joinedIn _ hx _ hb
  let g := FundamentalGroup.fromPath ((mk (a.map f.continuous)).trans (mk p))
  have h : Sheet f g.toPath U x := ⟨a, p, hp, rfl⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (FundamentalGroup.map f b).range g
  obtain ⟨l, hl⟩ := k.property
  refine ⟨QuotientGroup.mk g, ?_⟩
  unfold part
  rw [hk, ← hl]
  exact h.prepend l

theorem part_unique (hu : IsSimplyConnected U) {i j : Labels f b}
    (hi : part f b U i x) (hj : part f b U j x) : i = j := by
  obtain ⟨a, p, hp, he⟩ := hi
  obtain ⟨c, r, hr, hf⟩ := hj
  rw [inside_unique hu hr hp] at hf
  let k := FundamentalGroup.fromPath (mk (c.trans a.symm))
  have h : i.out * FundamentalGroup.map f b k = j.out := by
    ext
    change ((mk ((c.trans a.symm).map f.continuous)).trans
      (FundamentalGroup.toPath i.out)) = FundamentalGroup.toPath j.out
    rw [← he, ← hf, Path.map_trans, ← Path.map_symm, mk_trans, mk_symm, trans_assoc,
      ← trans_assoc (mk (a.map f.continuous)).symm, symm_trans, refl_trans]
  have heq : (QuotientGroup.mk i.out : Labels f b) = QuotientGroup.mk j.out :=
    QuotientGroup.eq.mpr ⟨k, by rw [← h, inv_mul_cancel_left]⟩
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at heq

theorem part_open [LocallyPathConnectedSpace X] (hu : IsOpen U) (i : Labels f b) :
    IsOpen {x | part f b U i x} := Sheet.isOpen hu

end AlexanderSpanier
