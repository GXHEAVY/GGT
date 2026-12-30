/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BallMap
public import GGT.Ends.LocalGate

/-!
# Vertex ends that escape every ball

**Sources.** Bürger and Kurkofka, [Part I, Lemma 2.6](https://arxiv.org/pdf/2004.00594#page=6),
credit Carmesin with a ray criterion for undominated ends. Apply it to a
breadth-first tree of a ball. Here we give a separator proof and test
all maps of bounded displacement. Compare Krön's test on individual rays
in [§5](https://arxiv.org/pdf/math/0010033#page=9).
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {e : D.end}

/-- Each closed ball misses a component selected by the end. -/
def EscapesBalls (o : V) (e : D.end) : Prop :=
  ∀ n : ℕ, ∃ K : Finset V, ∀ x ∈ (e.val (op K)).supp, n < D.dist x o

theorem Connected.escapesBalls_iff (c : D.Connected) (o : V) (e : D.end) :
    EscapesBalls o e ↔ ∀ (u : V → V) (r : ℕ), (∀ x, D.dist (u x) x ≤ r) → MapsEnd u e e := by
  classical
  constructor
  · intro h u r hu K
    let m := K.sup fun x ↦ D.dist x o
    obtain ⟨L, hl⟩ := h (m + r)
    refine ⟨K ∪ L, fun x hx ↦ c.mem_of_dist_le
      (end_subset e (show K ⊆ K ∪ L from Finset.subset_union_left) hx)
      (hu x) (fun z hz ↦ ?_)⟩
    have h₁ := hl x (end_subset e (show L ⊆ K ∪ L from Finset.subset_union_right) hx)
    have h₂ : D.dist z o ≤ m := Finset.le_sup (f := fun z ↦ D.dist z o) hz
    have hd := c.dist_triangle (u := x) (v := z) (w := o)
    rw [dist_comm (u := x) (v := z)] at hd
    omega
  · intro h n
    let u (x : V) := if D.dist x o ≤ n then o else x
    have hd (x : V) : D.dist (u x) x ≤ n := by
      unfold u
      split
      · rwa [dist_comm]
      · simp
    obtain ⟨K, hk⟩ := h u n hd {o}
    refine ⟨K, fun x hx ↦ lt_of_not_ge fun he ↦ ?_⟩
    exact (hk hx).choose (Finset.mem_singleton.mpr (ite_eq_left he))

theorem Connected.escapesBalls [D.LocallyFinite] (c : D.Connected) (o : V) (e : D.end) :
    EscapesBalls o e := by
  classical
  intro n
  have h := c.finite_closedBall o n
  exact ⟨h.toFinset, fun _ hx ↦ lt_of_not_ge fun he ↦ hx.choose (h.mem_toFinset.mpr he)⟩

/-- If a ball approaches an undominated end then smaller balls do too.
Cut the centre off from the end and use the finitely many cut vertices. -/
theorem Connected.not_approaches_ball (c : D.Connected) (hu : ∀ v, ¬ DominatesEnd v e)
    (o : V) (n : ℕ) : ¬ ApproachesEnd {x | D.dist x o ≤ n} e := by
  classical
  induction n generalizing o with
  | zero =>
    intro h
    obtain ⟨x, hx, hx'⟩ := h {o}
    exact hx'.choose (Finset.mem_singleton.mpr (c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)))
  | succ n ih =>
    intro h
    have hn := hu o
    unfold DominatesEnd at hn
    push Not at hn
    obtain ⟨K, ho, hk⟩ := hn
    have ha : ApproachesEnd (⋃ z ∈ (K : Set V), {x | D.dist z x ≤ n}) e := by
      intro L
      obtain ⟨x, hx, he⟩ := h (K ∪ L)
      have hx' := end_subset e (show K ⊆ K ∪ L from Finset.subset_union_left) he
      refine ⟨x, ?_, end_subset e Finset.subset_union_right he⟩
      by_contra hm
      have hf (z : V) (hz : z ∈ (K : Set V)) : n < D.dist z x :=
        lt_of_not_ge fun hd ↦ hm (mem_iUnion₂.mpr ⟨z, hz, hd⟩)
      change D.dist x o ≤ n + 1 at hx
      rw [dist_comm] at hx
      apply hk
      rcases (c.dist_le_succ_iff o x n).mp hx with h | ⟨z, hz, ha⟩
      · exact c.mem_of_dist_le hx' h hf
      · exact ComponentCompl.mem_of_adj _ _ (c.mem_of_dist_le hx' hz hf) ho ha
    obtain ⟨z, _, hz⟩ := (approachesEnd_iUnion_iff K.finite_toSet _).mp ha
    apply ih z
    simpa only [dist_comm (u := z)] using hz

theorem Connected.escapesBalls_iff_undominated (c : D.Connected) (o : V) (e : D.end) :
    EscapesBalls o e ↔ ∀ v, ¬ DominatesEnd v e := by
  constructor
  · intro h v hv
    obtain ⟨K, hk⟩ := h (1 + D.dist v o)
    obtain ⟨x, hx, he⟩ := dominatesEnd_iff.mp hv K
    have hd := c.dist_triangle (u := x) (v := v) (w := o)
    rw [dist_eq_one_iff_adj.mpr (show D.Adj v x from hx).symm] at hd
    exact (hk x he).not_ge hd
  · intro h n
    have hn := c.not_approaches_ball h o n
    unfold ApproachesEnd at hn
    push Not at hn
    obtain ⟨K, hk⟩ := hn
    exact ⟨K, fun x hx ↦ lt_of_not_ge fun he ↦ hk x he hx⟩

theorem Connected.undominated_iff_bounded (c : D.Connected) (e : D.end) :
    (∀ v, ¬ DominatesEnd v e) ↔
      ∀ (u : V → V) (r : ℕ), (∀ x, D.dist (u x) x ≤ r) → MapsEnd u e e := by
  obtain ⟨o⟩ := c.nonempty
  exact (c.escapesBalls_iff_undominated o e).symm.trans (c.escapesBalls_iff o e)

/-- One step already tests invariance under every bounded displacement. -/
theorem Connected.undominated_iff_one (c : D.Connected) (e : D.end) :
    (∀ v, ¬ DominatesEnd v e) ↔ ∀ u : V → V, (∀ x, D.dist (u x) x ≤ 1) → MapsEnd u e e := by
  classical
  refine ⟨fun h u ↦ (c.undominated_iff_bounded e).mp h u 1, fun h v hv ↦ ?_⟩
  let u (x : V) := if D.Adj v x then v else x
  have hd (x : V) : D.dist (u x) x ≤ 1 := by
    unfold u
    split
    · exact (dist_eq_one_iff_adj.mpr ‹_›).le
    · simp
  apply (h u hd).not_approaches_fibre v
  intro K
  obtain ⟨x, hx, he⟩ := dominatesEnd_iff.mp hv K
  exact ⟨x, ite_eq_left (show D.Adj v x from hx), he⟩

namespace BallEnd

/-- The finite-cut components refine the chosen components outside balls. -/
def Tracks (b : D.BallEnd o) (e : D.end) : Prop :=
  ∀ n, ∃ K : Finset V, (e.val (op K)).supp ⊆ (b.part n).supp

theorem Tracks.unique {b d : D.BallEnd o} (h : b.Tracks e) (k : d.Tracks e) : b = d := by
  apply BallEnd.ext
  funext n
  obtain ⟨K, hk⟩ := h n
  obtain ⟨L, hl⟩ := k n
  obtain ⟨x, hx, hy⟩ := end_common_vertex e K L
  exact (hk hx).choose_spec.symm.trans (hl hy).choose_spec

theorem Tracks.toEnd_eq {b : D.BallEnd o} (h : b.Tracks e) : b.toEnd = e := by
  apply Subtype.ext
  funext K
  obtain ⟨n, hn⟩ := b.liesOver_toEnd K.unop
  obtain ⟨L, hl⟩ := h n
  obtain ⟨x, hx, hy⟩ := end_common_vertex e L K.unop
  exact (hn (hl hx)).choose_spec.symm.trans hy.choose_spec

theorem exists_tracks_iff : (∃ b : D.BallEnd o, b.Tracks e) ↔ EscapesBalls o e := by
  constructor
  · rintro ⟨b, hb⟩ n
    obtain ⟨K, hk⟩ := hb n
    exact ⟨K, fun x hx ↦ b.far n (hk hx)⟩
  · intro h
    have hex (n : ℕ) : ∃ C : D.ComponentCompl {z | D.dist z o ≤ n},
        ∃ K : Finset V, (e.val (op K)).supp ⊆ C.supp := by
      obtain ⟨K, hk⟩ := h n
      obtain ⟨C, hc⟩ := (e.val (op K)).exists_cover (L := {z | D.dist z o ≤ n})
        (fun x hx ↦ not_le.mpr (hk x hx))
      exact ⟨C, K, hc⟩
    choose C K hk using hex
    refine ⟨⟨C, ?_⟩, fun n ↦ ⟨K n, hk n⟩⟩
    intro i j hij
    have hs : {z | D.dist z o ≤ i} ⊆ {z | D.dist z o ≤ j} :=
      fun _ hz ↦ le_trans hz hij
    obtain ⟨x, hx, hy⟩ := end_common_vertex e (K j) (K i)
    exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
      ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
        (Set.not_disjoint_iff.mpr ⟨x, hk _ hx, hk _ hy⟩))

theorem Tracks.unique_above {b d : D.BallEnd o} (h : b.Tracks e) (hd : d.toEnd = e) :
    b = d := by
  apply BallEnd.ext
  funext n
  obtain ⟨K, hk⟩ := h n
  have he : d.LiesOver e := hd ▸ d.liesOver_toEnd
  obtain ⟨m, hm⟩ := he K
  obtain ⟨x, hx, hy⟩ := d.common m n
  exact (hk (hm hx)).choose_spec.symm.trans hy.choose_spec

theorem unique_of_escapesBalls (h : EscapesBalls o e) :
    ∃! b : D.BallEnd o, b.toEnd = e := by
  obtain ⟨b, hb⟩ := exists_tracks_iff.mpr h
  exact ⟨b, hb.toEnd_eq, fun _ hd ↦ (hb.unique_above hd).symm⟩

theorem bijective_toEnd [D.LocallyFinite] (c : D.Connected) (o : V) :
    Function.Bijective (toEnd : D.BallEnd o → D.end) := by
  have h (e : D.end) := unique_of_escapesBalls (c.escapesBalls o e)
  exact ⟨fun b d he ↦ (h d.toEnd).unique he rfl, fun e ↦ (h e).exists⟩

end BallEnd
end SimpleGraph
