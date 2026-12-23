/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Ray
public import GGT.Metric.Graph

/-!
# Mapping graph ends

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=309).
A finite cut in the target can be enlarged by a fixed radius so that short
paths outside the enlargement cannot hit the original cut.
-/

@[expose] public section

namespace SimpleGraph

open Opposite Set

variable {V W U : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {F : SimpleGraph U}

/-- For every target cut, a sufficiently small source component maps into the
chosen target component. -/
def MapsEnd (f : V → W) (e : D.end) (d : E.end) : Prop :=
  ∀ K : Finset W, ∃ L : Finset V, MapsTo f (e.val (op L)).supp (d.val (op K)).supp

variable {f : V → W} {g : W → U} {e : D.end} {d : E.end} {a : F.end}

theorem MapsEnd.comp (hg : MapsEnd g d a) (hf : MapsEnd f e d) : MapsEnd (g ∘ f) e a := by
  intro K
  obtain ⟨L, hL⟩ := hg K
  obtain ⟨M, hM⟩ := hf L
  exact ⟨M, hL.comp hM⟩

theorem end_common_vertex (e : D.end) (K L : Finset V) :
    ∃ x, x ∈ (e.val (op K)).supp ∧ x ∈ (e.val (op L)).supp := by
  classical
  obtain ⟨x, hx⟩ := (e.val (op (K ∪ L))).nonempty
  exact ⟨x, end_subset e Finset.subset_union_left hx, end_subset e Finset.subset_union_right hx⟩

theorem MapsEnd.unique {d' : E.end} (h : MapsEnd f e d) (h' : MapsEnd f e d') :
    d = d' := by
  apply Subtype.ext
  funext K
  obtain ⟨L, hl⟩ := h K.unop
  obtain ⟨M, hm⟩ := h' K.unop
  obtain ⟨x, hx, hx'⟩ := end_common_vertex e L M
  exact (hl hx).choose_spec.symm.trans (hm hx').choose_spec

/-- A bounded move starting far enough from a cut stays in the same component. -/
theorem Connected.mem_of_dist_le (c : E.Connected) {K : Set W} {C : E.ComponentCompl K}
    {x y : W} {r : ℕ} (hx : x ∈ C) (hd : E.dist y x ≤ r)
    (hfar : ∀ z ∈ K, r < E.dist z x) : y ∈ C := by
  have out : y ∉ K := fun hy ↦ (hfar y hy).not_ge hd
  induction r generalizing y with
  | zero =>
    rw [c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)]
    exact hx
  | succ r ih =>
    have h : ∀ z ∈ K, r < E.dist z x := fun z hz ↦ Nat.lt_of_succ_lt (hfar z hz)
    rcases (c.dist_le_succ_iff y x r).mp hd with hy | ⟨z, hz, ha⟩
    · exact ih hy h out
    · exact ComponentCompl.mem_of_adj z y (ih hz h (fun hk ↦ (h z hk).not_ge hz)) out ha

/-- It suffices that adjacent images are uniformly close and that inverse images
of bounded neighbourhoods of finite sets are finite. -/
theorem Connected.exists_mapsEnd (c : E.Connected) {r : ℕ}
    (hadj : ∀ x y, D.Adj x y → E.dist (f y) (f x) ≤ r)
    (hfar : ∀ K : Finset W, ∃ L : Finset V, ∀ x ∉ L, ∀ z ∈ K, r < E.dist z (f x))
    (e : D.end) : ∃ d : E.end, MapsEnd f e d := by
  have hex (K : Finset W) : ∃ C : E.ComponentCompl K, ∃ L : Finset V,
      MapsTo f (e.val (op L)).supp C.supp := by
    obtain ⟨L, hl⟩ := hfar K
    have far (x : V) (hx : x ∉ (L : Set V)) : ∀ z ∈ (K : Set W), r < E.dist z (f x) :=
      hl x hx
    obtain ⟨x, hx⟩ := (e.val (op L)).nonempty
    have out : f x ∉ (K : Set W) := by
      intro h
      have := far x hx.choose _ h
      simp at this
    let C := E.componentComplMk out
    refine ⟨C, L, fun y hy ↦ ?_⟩
    have step (u v : V) (hu : u ∉ (L : Set V)) (ha : D.Adj u v) (h : f u ∈ C) : f v ∈ C :=
      c.mem_of_dist_le h (hadj u v ha) (far u hu)
    have he := ComponentCompl.eq_of_mem (D := D) (K := (L : Set V)) (fun v ↦ f v ∈ C)
      (fun u v hu hv ha ↦ propext ⟨step u v hu ha, step v u hv ha.symm⟩) hx hy
    exact he.mp (E.componentComplMk_mem out)
  choose C L hl using hex
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, fun K ↦ ⟨L K, hl K⟩⟩
  intro K M h
  obtain ⟨x, hx, hx'⟩ := end_common_vertex e (L K.unop) (L M.unop)
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom h) _).mpr
    (Set.not_disjoint_iff.mpr ⟨f x, hl _ hx, hl _ hx'⟩)

end SimpleGraph
