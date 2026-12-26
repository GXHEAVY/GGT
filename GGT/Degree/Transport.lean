/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Sheets
public import Mathlib.Topology.Subpath

/-!
# Transporting local degree contributions

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
uses connectedness of the intermediate covering space. Here we subdivide
a path into chart segments and move a nonzero contribution along the path.
-/

@[expose] public section

namespace AlexanderSpanier

open Set Topology Path.Homotopic.Quotient
open scoped unitInterval

local notation "pathClass" => Path.Homotopic.Quotient.mk

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} (B : Orientation Y n)

namespace Orientation

variable (f : C(X, Y)) {b : X} {y z : Y} {U V : Set Y}

/-- The contribution on the specified sheet is nonzero in a neighbourhood. -/
def Active (q : Path.Homotopic.Quotient (f b) y) : Prop :=
  ∃ U ∈ B.basis, y ∈ U ∧ ¬ Exact (cut (Sheet f q U) (pull f (B.rep U)))

variable [LocallyPathConnectedSpace X] [T2Space Y]

theorem refine_sheet (q : Path.Homotopic.Quotient (f b) y)
    (hu : U ∈ B.basis) (hv : V ∈ B.basis) (hs : V ⊆ U) (hy : y ∈ V) :
    Exact (cut (Sheet f q U) (pull f (B.rep U))) ↔
    Exact (cut (Sheet f q V) (pull f (B.rep V))) := by
  have he := (B.compatible U hu V hv hs).cut_pull f.continuous
    (Sheet.locallyDecided (f := f) (q := q) (B.isOpen _ hu))
  change Exact (cut (Sheet f q U) (pull f (B.rep U) - pull f (B.rep V))) at he
  rw [cut_sub] at he
  have heq : cut (Sheet f q U) (pull f (B.rep V)) = cut (Sheet f q V) (pull f (B.rep V)) := by
    obtain ⟨K, _, hk, ht⟩ := B.supported _ hv
    apply cut_ext
    intro v h
    exact Sheet.shrink (B.simple _ hu) (B.simple _ hv).isPathConnected hs hy
      (hk (ht (f ∘ v) h 0))
  rw [heq] at he
  exact exact_iff_of_sub he

theorem active_iff (q : Path.Homotopic.Quotient (f b) y) (hu : U ∈ B.basis) (hy : y ∈ U) :
    B.Active f q ↔ ¬ Exact (cut (Sheet f q U) (pull f (B.rep U))) := by
  refine ⟨?_, fun h ↦ ⟨U, hu, hy, h⟩⟩
  rintro ⟨V, hv, hz, hn⟩ he
  obtain ⟨W, hw, h, hs⟩ := B.small y (U ∩ V)
    (((B.isOpen U hu).inter (B.isOpen V hv)).mem_nhds ⟨hy, hz⟩)
  exact hn ((B.refine_sheet f q hv hw (hs.trans inter_subset_right) h).mpr
    ((B.refine_sheet f q hu hw (hs.trans inter_subset_left) h).mp he))

/-- A chart segment leaves the chosen part of the pullback unchanged. -/
theorem active_segment (q : Path.Homotopic.Quotient (f b) y) (hu : U ∈ B.basis)
    (p : Path y z) (hp : ∀ t, p t ∈ U) :
    B.Active f q ↔ B.Active f (q.trans (pathClass p)) := by
  have hj : JoinedIn U y z := ⟨p, hp⟩
  have he : Sheet f q U = Sheet f (q.trans (pathClass p)) U :=
    funext fun _ ↦ propext (Sheet.transport hp)
  rw [B.active_iff f q hu hj.source_mem, B.active_iff f _ hu hj.target_mem, he]

omit [LocallyPathConnectedSpace X] [T2Space Y] in
private theorem active_cast {y' z' : Y} (hy : y' = y) (hz : z' = z)
    (p : Path y z) (h : ∀ q : Path.Homotopic.Quotient (f b) y',
      B.Active f q ↔ B.Active f (q.trans (pathClass (p.cast hy hz)))) :
    ∀ q : Path.Homotopic.Quotient (f b) y, B.Active f q ↔ B.Active f (q.trans (pathClass p)) := by
  subst y' z'
  exact h

theorem active_path (q : Path.Homotopic.Quotient (f b) y) (p : Path y z) :
    B.Active f q ↔ B.Active f (q.trans (pathClass p)) := by
  choose W hw hm _ using fun t : I ↦ B.small (p t) univ Filter.univ_mem
  have cover : univ ⊆ ⋃ t, p ⁻¹' W t := fun t _ ↦ mem_iUnion.mpr ⟨t, hm t⟩
  obtain ⟨t, ht, hmono, ⟨m, hlast⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i ↦ (B.isOpen _ (hw i)).preimage p.continuous) cover
  apply B.active_cast f p.source p.target p _ q
  intro r
  have aux (k : ℕ) :
      B.Active f r ↔ B.Active f (r.trans (pathClass (p.subpath 0 (t k)))) := by
    induction k with
    | zero => rw [ht, Path.subpath_self, mk_refl, trans_refl]
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      have hp : ∀ s, p.subpath (t k) (t (k + 1)) s ∈ W i := by
        rw [← range_subset_iff, Path.range_subpath_of_le _ _ _ (hmono (Nat.le_succ _))]
        exact image_subset_iff.mpr hi
      have hh := ih.trans (B.active_segment f _ (hw i) _ hp)
      rwa [trans_assoc, Path.Homotopic.mk_subpath_trans_mk_subpath] at hh
  specialize aux m
  rwa [hlast _ le_rfl, Path.subpath_zero_one] at aux

end Orientation

end AlexanderSpanier
