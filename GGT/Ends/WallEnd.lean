/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallChoice
public import GGT.Ends.Domination
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Recovering ends from orientations

**Sources.** Chen, Poulin, Tao and Tserunyan,
[Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=19)
compare end compactification and convex orientations for finite hyperplanes.
We separate the hypotheses for injectivity and surjectivity of a map of sets to
Mathlib ends. We use the domination test from Bürger and Kurkofka,
[Part III, preprint Lemma 3.6](https://arxiv.org/pdf/2004.00592#page=12),
to study limits along a given end. For the finite coordinate tests see Bowditch,
[Lemma 11.12.2](https://bhbowditch.com/papers/median-algebras.pdf#page=113).
-/

@[expose] public section

open Filter Set Opposite
open scoped symmDiff

namespace SimpleGraph.WallDual

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}

/-- A label is constant along every edge avoiding its own finite exceptional set.
For example one endpoint of a tree edge suffices. -/
def FiniteCrossingCover (D : SimpleGraph V) (W : V → Set ι) : Prop :=
  ∀ i, ∃ K : Finset V, ∀ x y, x ∉ K → y ∉ K → D.Adj x y → (i ∈ W x ↔ i ∈ W y)

namespace Boundary

/-- Each individual choice is witnessed in every component of the selected end. -/
theorem witness (h : D.IsWallMap W) (g : D.IsMedianGraph) (b : Boundary W)
    (K : Finset V) (i : ι) :
    ∃ x ∈ ((b.toEnd h g).val (op K)).supp, (i ∈ W x ↔ i ∈ b.val) := by
  classical
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨x, hx, hx'⟩ := b.sectors_meet h g F {i}
  exact ⟨x, hf hx, hx' i (Finset.mem_singleton_self i)⟩

theorem toEnd_injective (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hc : FiniteCrossingCover D W) : Function.Injective (fun b : Boundary W ↦ b.toEnd h g) := by
  intro b d he
  change b.toEnd h g = d.toEnd h g at he
  apply Subtype.ext
  ext i
  obtain ⟨K, hk⟩ := hc i
  obtain ⟨x, hx, ha⟩ := witness h g b K i
  obtain ⟨y, hy, hb⟩ := witness h g d K i
  rw [he] at hx
  have eq := ComponentCompl.eq_of_mem (K := (K : Set V)) (D := D) (fun v ↦ i ∈ W v)
    (fun u v hu hv a ↦ propext (hk u v hu hv a)) hx hy
  exact ha.symm.trans ((Iff.of_eq eq).trans hb)

private theorem closer (c : D.Connected) {x z : V} (hz : z ≠ x) :
    ∃ y : D.neighborSet x, D.dist y.val z < D.dist x z := by
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x z
  cases p with
  | nil => contradiction
  | @cons _ y _ e q =>
    exact ⟨⟨y, e⟩, by rw [← hp, Walk.length_cons]; exact Nat.lt_succ_of_le (dist_le q)⟩

/-- Finitely many labels suffice to distinguish a locally finite vertex
from every other vertex. -/
theorem isolate [D.LocallyFinite] (h : D.IsWallMap W) (c : D.Connected) (x : V) :
    ∃ F : Finset ι, ∀ z, (∀ i ∈ F, (i ∈ W z ↔ i ∈ W x)) → z = x := by
  classical
  choose f hf using fun y : D.neighborSet x ↦ h (show D.Adj x y.val from y.property)
  refine ⟨Finset.univ.image f, fun z hz ↦ ?_⟩
  by_contra hn
  obtain ⟨y, hy⟩ := closer c hn
  have hs := hz _ (Finset.mem_image_of_mem f (Finset.mem_univ y))
  have hd := (hf y).2 z hy
  rw [mem_symmDiff] at hd
  tauto

/-- Use the same ultrafilter when comparing different families of vertices. -/
theorem limit_of_separation (W : V → Set ι)
    {α : Type*} (U : Ultrafilter α) (x : α → V)
    (esc : ∀ y, ∃ F : Finset ι, ∀ᶠ k in U.toFilter, ¬ ∀ i ∈ F, x k ∈ side W (W y) i) :
    ∃ b : Boundary W, ∀ F, ∀ᶠ k in U.toFilter, x k ∈ b.sector F := by
  classical
  let s := {i | ∀ᶠ k in U.toFilter, i ∈ W (x k)}
  have hi (i : ι) : ∀ᶠ k in U.toFilter, (i ∈ W (x k) ↔ i ∈ s) := by
    by_cases hmem : i ∈ s
    · exact Eventually.mono (show ∀ᶠ k in U.toFilter, i ∈ W (x k) from hmem)
        fun _ hK ↦ iff_of_true hK hmem
    · have hno : ∀ᶠ k in U.toFilter, i ∉ W (x k) := Ultrafilter.eventually_not.mpr hmem
      exact hno.mono fun _ hK ↦ iff_of_false hK hmem
  have hall (F : Finset ι) : ∀ᶠ k in U.toFilter, ∀ i ∈ F, (i ∈ W (x k) ↔ i ∈ s) :=
    (eventually_all_finset F).mpr fun i _ ↦ hi i
  have consistent : Consistent W s := by
    intro i j
    obtain ⟨k, hk⟩ := ((hi i).and (hi j)).exists
    exact ⟨x k, hk⟩
  have missing : s ∉ range W := by
    rintro ⟨y, hy⟩
    obtain ⟨F, hf⟩ := esc y
    obtain ⟨k, hk, ha⟩ := (hf.and (hall F)).exists
    rw [← hy] at ha
    exact hk ha
  exact ⟨⟨s, consistent, missing⟩, hall⟩

private theorem limit [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {α : Type*} (U : Ultrafilter α) (x : α → V)
    (esc : ∀ y, ∀ᶠ k in U.toFilter, x k ≠ y) :
    ∃ b : Boundary W, ∀ F, ∀ᶠ k in U.toFilter, x k ∈ b.sector F := by
  apply limit_of_separation
  intro y
  obtain ⟨F, hf⟩ := isolate h g.connected y
  exact ⟨F, (esc y).mono fun _ hn hs ↦ hn (hf _ hs)⟩

/-- Finitely many coordinate tests separate a vertex from a component
beyond a finite cut sparing the vertex, even at infinite degree. -/
theorem separate_component (h : D.IsWallMap W) (c : D.Connected)
    {y : V} {K : Finset V} {C : D.ComponentCompl K} (hy : y ∉ K) (hn : y ∉ C) :
    ∃ F : Finset ι, ∀ x ∈ C, ¬ ∀ i ∈ F, x ∈ side W (W y) i := by
  classical
  have miss (z : K) : ∃ i, z.val ∉ side W (W y) i := by
    by_contra! hz
    have he := h.injective c (show W z.val = W y from Set.ext hz)
    exact hy (he ▸ z.property)
  choose f hf using miss
  refine ⟨K.attach.image f, fun x hx ha ↦ ?_⟩
  obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist y x
  obtain ⟨z, hz, hk⟩ := q.meets_cut hn hx
  let w : K := ⟨z, hk⟩
  exact hf w ((side_halfspace h c (W y) (f w)).1 y Iff.rfl x
    (ha _ (Finset.mem_image_of_mem _ (Finset.mem_attach K w)))
    (c.mem_vertexInterval_of_shortest hq hz))

/-- Every finite list of requested sides is realised in the set. -/
def Adherent (b : Boundary W) (s : Set V) : Prop :=
  ∀ F, ∃ x ∈ s, x ∈ b.sector F

theorem Adherent.meets (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {b : Boundary W} {s : Set V} (ha : b.Adherent s) (K : Finset V) :
    ∃ x ∈ s, x ∈ ((b.toEnd h g).val (op K)).supp := by
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨x, hx, hx'⟩ := ha F
  exact ⟨x, hx, hf hx'⟩

/-- Each cut may use a different vertex. A single choice works for all sectors. -/
theorem exists_adherent_iff_of_undominated (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (s : Set V) (e : D.end) (hu : ∀ v, ¬ DominatesEnd v e) :
    (∃ b : Boundary W, b.toEnd h g = e ∧ b.Adherent s) ↔ ApproachesEnd s e := by
  classical
  constructor
  · rintro ⟨b, rfl, ha⟩
    exact ha.meets h g
  intro hs
  unfold ApproachesEnd at hs
  choose x hx using hs
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have he (K : Finset V) : ∀ᶠ L in U.toFilter, x L ∈ (e.val (op K)).supp := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop K] with L hL
    exact end_subset e hL (hx L).2
  have esc (y : V) : ∃ F : Finset ι, ∀ᶠ L in U.toFilter, ¬ ∀ i ∈ F, x L ∈ side W (W y) i := by
    have hn := hu y
    unfold DominatesEnd at hn
    push Not at hn
    obtain ⟨K, hk, hy⟩ := hn
    obtain ⟨F, hf⟩ := separate_component h g.connected (C := e.val (op K)) hk hy
    exact ⟨F, (he K).mono fun _ hh ↦ hf _ hh⟩
  obtain ⟨b, hb⟩ := limit_of_separation W U x esc
  have ha : b.Adherent s := by
    intro F
    obtain ⟨L, hl⟩ := (hb F).exists
    exact ⟨x L, (hx L).1, hl⟩
  refine ⟨b, ?_, ha⟩
  by_contra hn
  obtain ⟨K, hd⟩ := exists_disjoint_components hn
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨L, hl, ha⟩ := ((he K).and (hb F)).exists
  exact Set.disjoint_left.mp hd (hf ha) hl

theorem exists_adherent_iff [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (s : Set V) (e : D.end) :
    (∃ b : Boundary W, b.toEnd h g = e ∧ b.Adherent s) ↔
      ∀ K : Finset V, ∃ x ∈ s, x ∈ (e.val (op K)).supp :=
  exists_adherent_iff_of_undominated h g s e fun v ↦ not_dominatesEnd v e

/-- A single label excluding v singles out at most one neighbour of v. -/
theorem not_adherent_neighbors (h : D.IsWallMap W) (c : D.Connected)
    (b : Boundary W) (v : V) : ¬ b.Adherent (D.neighborSet v) := by
  classical
  intro ha
  obtain ⟨i, hi⟩ : ∃ i, v ∉ side W b.val i := by
    by_contra! hv
    exact b.property.2 ⟨v, Set.ext hv⟩
  obtain ⟨x, hx, hx'⟩ := ha {i}
  have diff (y : V) (hy : y ∈ D.neighborSet v) (hy' : y ∈ side W b.val i) :
      W v ∆ W y = {i} := by
    obtain ⟨j, hj, _⟩ := h hy
    have he : i ∈ W v ∆ W y := by
      simp only [side, mem_ofPred_eq, mem_symmDiff] at hi hy' ⊢
      tauto
    rw [hj] at he
    rw [hj, mem_singleton_iff.mp he]
  apply b.property.2
  refine ⟨x, Set.ext fun j ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := ha {i, j}
  have he : W v ∆ W x = W v ∆ W y :=
    (diff x hx (hx' i (by simp))).trans (diff y hy (hy' i (by simp))).symm
  have eq := congrArg (fun r ↦ W v ∆ r) he
  simp only [symmDiff_symmDiff_cancel_left] at eq
  rw [h.injective c eq]
  exact hy' j (by simp)

theorem undominated_iff (h : D.IsWallMap W) (g : D.IsMedianGraph) (e : D.end) :
    (∀ v, ¬ DominatesEnd v e) ↔
      ∀ s, ApproachesEnd s e → ∃ b : Boundary W, b.toEnd h g = e ∧ b.Adherent s := by
  refine ⟨fun hu s ↦ (exists_adherent_iff_of_undominated h g s e hu).mpr, ?_⟩
  intro he v hv
  obtain ⟨b, _, hb⟩ := he _ (dominatesEnd_iff.mp hv)
  exact not_adherent_neighbors h g.connected b v hb

theorem toEnd_surjective [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph) :
    Function.Surjective (fun b : Boundary W ↦ b.toEnd h g) := by
  intro e
  obtain ⟨b, he, _⟩ := (exists_adherent_iff h g univ e).mpr fun K ↦ by
    obtain ⟨x, hx⟩ := (end_component_infinite e K).nonempty
    exact ⟨x, mem_univ _, hx⟩
  exact ⟨b, he⟩

/-- If edges crossing label i escape every finite cut, two boundary choices
differing on i alone determine the same end. -/
theorem same_end_of_escaping_edges [D.LocallyFinite] (h : D.IsWallMap W)
    (g : D.IsMedianGraph) (i : ι)
    (esc : ∀ K : Finset V, ∃ x y, x ∉ K ∧ y ∉ K ∧ D.Adj x y ∧ ¬ (i ∈ W x ↔ i ∈ W y)) :
    ∃ b d : Boundary W, b.val ∆ d.val = {i} ∧ b.toEnd h g = d.toEnd h g := by
  classical
  choose x y he using esc
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have large (K : Finset V) : ∀ᶠ L in U.toFilter, K ⊆ L :=
    (eventually_ge_atTop K).filter_mono (Ultrafilter.of_le _)
  have avoids (z : Finset V → V) (hz : ∀ K, z K ∉ K) (a : V) :
      ∀ᶠ L in U.toFilter, z L ≠ a := by
    filter_upwards [large {a}] with L hL
    exact fun ha ↦ hz L (hL (Finset.mem_singleton.mpr ha))
  obtain ⟨b, hb⟩ := limit h g U x (avoids x fun K ↦ (he K).1)
  obtain ⟨d, hd⟩ := limit h g U y (avoids y fun K ↦ (he K).2.1)
  refine ⟨b, d, ?_, ?_⟩
  · ext j
    obtain ⟨K, hx, hy⟩ := ((hb {j}).and (hd {j})).exists
    have hj : j ∈ W (x K) ↔ j ∈ b.val := hx j (Finset.mem_singleton_self _)
    have hk : j ∈ W (y K) ↔ j ∈ d.val := hy j (Finset.mem_singleton_self _)
    obtain ⟨l, hl, _⟩ := h (he K).2.2.1
    have hi : i = l := by
      have := (he K).2.2.2
      rw [← mem_singleton_iff, ← hl, mem_symmDiff]
      tauto
    rw [mem_symmDiff, ← hj, ← hk, ← mem_symmDiff, hl, hi]
  · by_contra hn
    obtain ⟨K, hk⟩ := exists_disjoint_components hn
    obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
    obtain ⟨G, hg⟩ := d.tendsTo_toEnd h g K
    obtain ⟨L, hl, hx, hy⟩ := ((large K).and ((hb F).and (hd G))).exists
    have hm := ComponentCompl.mem_of_adj _ _ (hf hx) (fun ha ↦ (he L).2.1 (hl ha))
      (he L).2.2.1
    exact Set.disjoint_left.mp hk hm (hg hy)

theorem toEnd_bijective_iff [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph) :
    Function.Bijective (fun b : Boundary W ↦ b.toEnd h g) ↔ FiniteCrossingCover D W := by
  refine ⟨fun hb i ↦ ?_, fun hc ↦ ⟨toEnd_injective h g hc, toEnd_surjective h g⟩⟩
  by_contra hn
  push Not at hn
  obtain ⟨b, d, he, hd⟩ := same_end_of_escaping_edges h g i fun K ↦ by
    obtain ⟨x, y, hx, hy, a, hi⟩ := hn K
    exact ⟨x, y, hx, hy, a, by tauto⟩
  have := hb.1 hd
  subst d
  have hi : i ∈ b.val ∆ b.val := he.symm ▸ mem_singleton i
  simp at hi

end Boundary
end SimpleGraph.WallDual
