/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordSphere
public import GGT.GroupAction.SchreierMetric
public import GGT.Tree.Expansion
public import GGT.Metric.GateImage
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Isoperimetry in Cayley graphs

**Sources.** Druţu and Kapovich,
[Propositions 8.90–91](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=303),
compare a finite set with its vertex boundary. We use
[Correia and Troyanov, (3.11)–(3.15)](https://arxiv.org/pdf/2308.15376#page=9)
and their [outer version (3.22)](https://arxiv.org/pdf/2308.15376#page=13),
switching from left to right multiplication. Both choices of endpoint in
[Definition 1.43](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=36) work.
-/

@[expose] public section

namespace Group.Generators

open SimpleGraph Set

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι] {s : Set G}

variable {B : Set G}

/-- Choose the inside or outside endpoints of all edges leaving the set. -/
def IsVertexBoundary (s B : Set G) : Prop :=
  B = (mulCayley (range P.val)).innerBoundary s ∨
    B = (mulCayley (range P.val)).externalBoundary s

private theorem boundary_finite (hs : s.Finite)
    (hB : P.IsVertexBoundary s B) : B.Finite := by
  rcases hB with rfl | rfl
  · exact hs.subset fun _ h ↦ h.1
  refine finite_externalBoundary (fun x ↦ ?_) hs
  rw [P.mulCayley_neighborSet]
  apply Set.Finite.image
  exact (P.finite_wordBall 1).subset fun _ hg ↦ le_of_eq hg

/-- The points lost under a right translation can be charged to the
chosen boundary at most once per letter. -/
theorem ncard_right_escape_le (hs : s.Finite) (hB : P.IsVertexBoundary s B) (g : G) :
    {x ∈ s | x * g ∉ s}.ncard ≤
      P.wordLength g * B.ncard := by
  let D := mulCayley (range P.val)
  let E (a : G) := {x ∈ s | x * a ∉ s}
  have hf : B.Finite := P.boundary_finite hs hB
  have step {a b : G} (e : D.Adj a b) : (E b).ncard ≤ (E a).ncard + B.ncard := by
    let T := {x ∈ s | x * a ∈ s ∧ x * b ∉ s}
    have ht : T.Finite := hs.subset fun _ h ↦ h.1
    have hsub : E b ⊆ E a ∪ T := by
      rintro x ⟨hx, hb⟩
      by_cases ha : x * a ∈ s
      · exact .inr ⟨hx, ha, hb⟩
      exact .inl ⟨hx, ha⟩
    have he : (E a).Finite := hs.subset fun _ h ↦ h.1
    have hle : T.ncard ≤ B.ncard := by
      rcases hB with rfl | rfl
      · exact ncard_le_ncard_of_injOn (· * a)
          (fun x h ↦ ⟨h.2.1, x * b, h.2.2, mulCayley_adj_mul_iff_right.mpr e⟩)
          (fun _ _ _ _ h ↦ mul_right_cancel h) hf
      · exact ncard_le_ncard_of_injOn (· * b)
          (fun x h ↦ mem_externalBoundary.mpr
            ⟨⟨x * a, h.2.1, mulCayley_adj_mul_iff_right.mpr e⟩, h.2.2⟩)
          (fun _ _ _ _ h ↦ mul_right_cancel h) hf
    exact (ncard_le_ncard hsub (he.union ht)).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add_left hle _))
  have path {a b : G} (p : D.Walk a b) :
      (E b).ncard ≤ (E a).ncard + p.length * B.ncard := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := step e
      rw [Walk.length_cons, Nat.succ_mul]
      omega
  obtain ⟨p, hp⟩ := P.mulCayley_connected.exists_walk_length_eq_dist 1 g
  rw [P.mulCayley_dist, inv_one, one_mul] at hp
  have he : E 1 = ∅ := by ext; simp [E]
  have := path p
  rwa [he, ncard_empty, zero_add, hp] at this

/-- Any common upper bound on pairwise word distances can be used as d. -/
theorem ncard_le_diameter_boundary [Infinite G] (hs : s.Finite) (hB : P.IsVertexBoundary s B)
    {d : ℕ}
    (hd : ∀ x ∈ s, ∀ y ∈ s, P.wordLength (x⁻¹ * y) ≤ d) :
    s.ncard ≤ (d + 1) * B.ncard := by
  obtain ⟨g, hg⟩ := P.exists_wordLength_eq (d + 1)
  have he : {x ∈ s | x * g ∉ s} = s := by
    ext x
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun h ↦ ?_⟩⟩
    have := hd x hx (x * g) h
    rw [inv_mul_cancel_left, hg] at this
    omega
  simpa only [he, hg] using P.ncard_right_escape_le hs hB g

/-- Double count pairs (x,g) with x in the set and xg outside. The ball
may be replaced by any finite collection of elements of length at most r. -/
theorem ncard_mul_sub_le_boundary (hs : s.Finite) (hB : P.IsVertexBoundary s B)
    {r : ℕ} (t : Finset G) (ht : ∀ g ∈ t, P.wordLength g ≤ r) :
    s.ncard * (t.card - s.ncard) ≤ t.card * (r * B.ncard) := by
  classical
  rw [ncard_eq_toFinset_card _ hs]
  apply Finset.card_mul_le_card_mul (fun x g ↦ x * g ∉ s)
  · intro x _
    have hstay : (t.filter fun g ↦ x * g ∈ s).card ≤ hs.toFinset.card := by
      apply Finset.card_le_card_of_injOn (x * ·)
      · intro g hg
        exact hs.mem_toFinset.mpr (Finset.mem_filter.mp hg).2
      · exact fun _ _ _ _ h ↦ mul_left_cancel h
    have := t.card_filter_add_card_filter_not (fun g ↦ x * g ∈ s)
    change _ ≤ (t.filter fun g ↦ x * g ∉ s).card
    omega
  · intro g hg
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
    simp only [hs.mem_toFinset]
    exact (P.ncard_right_escape_le hs hB g).trans (Nat.mul_le_mul_right _ (ht g hg))

/-- The vertex version of the Coulhon–Saloff-Coste inequality.
Every radius with at least twice the volume suffices, including in finite groups. -/
theorem ncard_le_growth_boundary (hs : s.Finite) (hB : P.IsVertexBoundary s B) {r : ℕ}
    (hr : 2 * s.ncard ≤ P.wordGrowth r) : s.ncard ≤ 2 * r * B.ncard := by
  let t := (P.finite_wordBall r).toFinset
  have he : t.card = P.wordGrowth r := (ncard_eq_toFinset_card _ (P.finite_wordBall r)).symm
  have h := P.ncard_mul_sub_le_boundary hs hB (r := r) t
    (fun _ hg ↦ (P.finite_wordBall r).mem_toFinset.mp hg)
  rw [he] at h
  apply Nat.le_of_mul_le_mul_left _ (P.wordGrowth_pos r)
  calc
    _ = s.ncard * P.wordGrowth r := Nat.mul_comm _ _
    _ ≤ s.ncard * (2 * (P.wordGrowth r - s.ncard)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (s.ncard * (P.wordGrowth r - s.ncard)) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left 2 h).trans_eq (by ac_rfl)

/-- The first radius in Proposition 8.91. Nonemptiness is needed for
the lower comparison with the ball at the preceding radius. -/
theorem existsUnique_growth_boundary [Infinite G] (hs : s.Finite) (hne : s.Nonempty)
    (hB : P.IsVertexBoundary s B) :
    ∃! k : ℕ, P.wordGrowth (k - 1) ≤ 2 * s.ncard ∧ 2 * s.ncard < P.wordGrowth k ∧
      s.ncard ≤ 2 * k * B.ncard := by
  classical
  have hex : ∃ k, 2 * s.ncard < P.wordGrowth k := ⟨_, P.radius_lt_wordGrowth _⟩
  let k := Nat.find hex
  have hk : 2 * s.ncard < P.wordGrowth k := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! h
    have hz : P.wordGrowth 0 = 1 := by
      simp [wordGrowth, wordLength_eq_zero_iff]
    rw [Nat.eq_zero_of_le_zero h, hz] at hk
    have := (ncard_pos hs).mpr hne
    omega
  have hprev : P.wordGrowth (k - 1) ≤ 2 * s.ncard :=
    le_of_not_gt (Nat.find_min hex (show k - 1 < k by omega))
  refine ⟨k, ⟨hprev, hk, P.ncard_le_growth_boundary hs hB hk.le⟩, ?_⟩
  rintro j ⟨hj, hj', _⟩
  have hle : k ≤ j := Nat.find_min' hex hj'
  by_contra h
  have := P.wordGrowth_mono (show k ≤ j - 1 by omega)
  omega

end Group.Generators
