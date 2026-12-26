/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Orientation
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Labelling the sheets over an open set by paths

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
uses the cover associated to the image subgroup. We use the corresponding
path classes directly. A path in the source followed by a short path inside
the chart determines a label, up to the image of the fundamental group.
-/

@[expose] public section

namespace AlexanderSpanier

open Set Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set Y}
  {x z : X} {u v w : Y}

theorem inside_trans {p : Path u v} {q : Path v w} (hp : ∀ t, p t ∈ U)
    (hq : ∀ t, q t ∈ U) : ∀ t, (p.trans q) t ∈ U := by
  rw [← range_subset_iff, Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)

theorem inside_unique (hu : IsSimplyConnected U) {p q : Path u v}
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : mk p = mk q := by
  have ht := inside_trans hp (q := q.symm) (fun t ↦ hq _)
  obtain ⟨H, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hu).2 _ _ ht
  have he := Path.Homotopic.Quotient.eq.mpr (show Path.Homotopic (p.trans q.symm) (.refl u)
    from ⟨H⟩)
  have := congrArg (fun a ↦ a.trans (mk q)) he
  simpa [trans_assoc] using this

variable {f : C(X, Y)} {b : X} {y : Y}

/-- The points labelled by q over U. -/
def Sheet (f : C(X, Y)) {b : X} {y : Y} (q : Path.Homotopic.Quotient (f b) y)
    (U : Set Y) (x : X) : Prop :=
  ∃ (a : Path b x) (p : Path (f x) y), (∀ t, p t ∈ U) ∧
    (mk (a.map f.continuous)).trans (mk p) = q

namespace Sheet

variable {q : Path.Homotopic.Quotient (f b) y}

theorem mem (h : Sheet f q U x) : f x ∈ U := by
  obtain ⟨_, p, hp, _⟩ := h
  exact (show JoinedIn U (f x) y from ⟨p, hp⟩).source_mem

theorem move (h : Sheet f q U x) (k : JoinedIn (f ⁻¹' U) x z) : Sheet f q U z := by
  obtain ⟨a, p, hp, rfl⟩ := h
  obtain ⟨c, hc⟩ := k
  let d := c.map f.continuous
  refine ⟨a.trans c, d.symm.trans p, inside_trans (fun t ↦ hc _) hp, ?_⟩
  rw [Path.map_trans, mk_trans, mk_trans, mk_symm, trans_assoc, ← trans_assoc (mk d),
    trans_symm, refl_trans]

theorem locallyDecided [LocallyPathConnectedSpace X] (hu : IsOpen U) :
    LocallyDecided (Sheet f q U) f U := by
  intro x hx
  have ht := (hu.preimage f.continuous).mem_nhds (x := x) hx
  exact ⟨pathComponentIn (f ⁻¹' U) x, pathComponentIn_mem_nhds ht,
    fun z hz ↦ ⟨fun h ↦ h.move (JoinedIn.symm hz), fun h ↦ h.move hz⟩⟩

theorem isOpen [LocallyPathConnectedSpace X] (hu : IsOpen U) :
    IsOpen {x | Sheet f q U x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨V, hv, he⟩ := locallyDecided (q := q) hu x (mem hx)
  exact Filter.mem_of_superset hv fun z hz ↦ (he z hz).mpr hx

theorem shrink (hu : IsSimplyConnected U) (hv : IsPathConnected V) (hs : V ⊆ U)
    (hy : y ∈ V) (hx : f x ∈ V) : Sheet f q U x ↔ Sheet f q V x := by
  constructor
  · rintro ⟨a, p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hv.joinedIn _ hx _ hy
    exact ⟨a, r, hr, by rw [inside_unique hu (fun t ↦ hs (hr t)) hp]⟩
  · rintro ⟨a, p, hp, he⟩
    exact ⟨a, p, fun t ↦ hs (hp t), he⟩

theorem transport {w : Y} {r : Path y w} (hr : ∀ t, r t ∈ U) :
    Sheet f q U x ↔ Sheet f (q.trans (mk r)) U x := by
  constructor
  · rintro ⟨a, p, hp, rfl⟩
    exact ⟨a, p.trans r, inside_trans hp hr, by rw [mk_trans, trans_assoc]⟩
  · rintro ⟨a, p, hp, he⟩
    refine ⟨a, p.trans r.symm, inside_trans hp (fun t ↦ hr _), ?_⟩
    rw [mk_trans, ← trans_assoc, he, trans_assoc, mk_symm, trans_symm, trans_refl]

end Sheet

end AlexanderSpanier
