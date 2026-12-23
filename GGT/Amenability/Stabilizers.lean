/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Foelner
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Amenability from an action and its stabilisers

**Source.** Juschenko, Nekrashevych and de la Salle, *Extensions of amenable
groups by recurrent groupoids*,
[Proposition 2.3](https://web.ma.utexas.edu/users/juschenko/files/Juschenko-Nekrashevych-Salle.pdf#page=3).
For each finite test, take a small-expansion set in one orbit. Lift it
using a second finite set in a point stabiliser. The orbit may vary with
the test, and the action need not be transitive.
-/

public section

open Set
open scoped Pointwise

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- A finite set with expansion strictly below (k+1)/k. -/
theorem FoelnerCondition.small_smul (h : FoelnerCondition G X) {K : Set G}
    (hk : K.Finite) (k : ℕ) :
    ∃ s : Set X, s.Finite ∧ k * (K • s).ncard < (k + 1) * s.ncard := by
  obtain ⟨s, hs, he⟩ := h K hk k
  refine ⟨s, hs, ?_⟩
  have hb := Nat.mul_le_mul_left k (ncard_le_ncard_sdiff_add_ncard (K • s) s hs)
  rw [Nat.mul_add] at hb
  rw [Nat.add_mul, one_mul] at he ⊢
  omega

private theorem orbit_step (g : G) (x y : X) : g • y ∈ orbit G x ↔ y ∈ orbit G x := by
  rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]

private theorem in_one_orbit {K : Set G} (hk : K.Finite) (k : ℕ)
    (s : Set X) (hs : s.Finite) (he : k * (K • s).ncard < (k + 1) * s.ncard) :
    ∃ (x : X) (t : Set X), t.Finite ∧ t ⊆ orbit G x ∧
      k * (K • t).ncard < (k + 1) * t.ncard := by
  obtain ⟨x, hx⟩ := (ncard_pos hs).mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt he))
  let u := s ∩ orbit G x
  let v := s \ orbit G x
  have hu : u.Finite := hs.inter_of_left _
  have hv : v.Finite := hs.sdiff
  by_cases h : k * (K • u).ncard < (k + 1) * u.ncard
  · exact ⟨x, u, hu, inter_subset_right, h⟩
  have hd : Disjoint (K • u) (K • v) := by
    refine disjoint_left.mpr fun y hy hy' ↦ ?_
    obtain ⟨a, _, z, hz, rfl⟩ := mem_smul.mp hy
    obtain ⟨b, _, t, ht, ht'⟩ := mem_smul.mp hy'
    apply ht.2
    rw [← orbit_step b x t, ht', orbit_step]
    exact hz.2
  have hn : s.ncard = u.ncard + v.ncard := ncard_inter_add_ncard_sdiff_eq_ncard _ _ hs |>.symm
  have hm : (K • s).ncard = (K • u).ncard + (K • v).ncard := by
    rw [← ncard_union_eq hd (hk.smul hu) (hk.smul hv), ← smul_union]
    simp [u, v]
  have hl : v.ncard < s.ncard :=
    ncard_lt_ncard ⟨sdiff_subset, fun h ↦ (h hx).2 (mem_orbit_self x)⟩ hs
  apply in_one_orbit hk k v hv
  rw [hn, hm, Nat.mul_add, Nat.mul_add] at he
  omega
termination_by s.ncard

/-- For a fixed test, one orbit suffices. -/
theorem FoelnerCondition.small_smul_in_orbit (h : FoelnerCondition G X) {K : Set G}
    (hk : K.Finite) (k : ℕ) :
    ∃ (x : X) (s : Set X), s.Finite ∧ s ⊆ orbit G x ∧
      k * (K • s).ncard < (k + 1) * s.ncard := by
  obtain ⟨s, hs, he⟩ := h.small_smul hk k
  exact in_one_orbit hk k s hs he

/-- A section of the orbit map and the corrections needed to translate
its representatives. -/
private theorem orbit_section (G : Type*) [Group G] [MulAction G X] (x : X) :
    ∃ (r : X → G) (c : G → X → stabilizer G x),
      (∀ y ∈ orbit G x, r y • x = y) ∧
      ∀ g : G, ∀ y ∈ orbit G x, g * r y = r (g • y) * (c g y : G) := by
  choose! r hr using fun y (hy : y ∈ orbit G x) ↦ mem_orbit_iff.mp hy
  have aux (g : G) (y : X) (hy : y ∈ orbit G x) :
      ∃ c : stabilizer G x, g * r y = r (g • y) * (c : G) := by
    have hc : (r (g • y))⁻¹ * (g * r y) ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hr y hy, inv_smul_eq_iff]
      exact (hr _ ((orbit_step g x y).mpr hy)).symm
    exact ⟨⟨_, hc⟩, (mul_inv_cancel_left _ _).symm⟩
  choose! c hc using aux
  exact ⟨r, c, hr, hc⟩

private theorem lift_small_smul {K : Set G} (hk : K.Finite) (k : ℕ) {x : X}
    (h : FoelnerCondition (stabilizer G x) (stabilizer G x))
    {s : Set X} (hs : s.Finite) (ho : s ⊆ orbit G x)
    (he : k * (K • s).ncard < (k + 1) * s.ncard) :
    ∃ u : Set G, u.Finite ∧ k ^ 2 * (K • u).ncard < (k + 1) ^ 2 * u.ncard := by
  obtain ⟨r, c, hr, hc⟩ := orbit_section G x
  let L := (fun p : G × X ↦ c p.1 p.2) '' (K ×ˢ s)
  have hl : L.Finite := (hk.prod hs).image _
  obtain ⟨t, ht, hb⟩ := h.small_smul hl k
  let f := fun p : X × stabilizer G x ↦ r p.1 * (p.2 : G)
  have hproj (y : X) (hy : y ∈ s) (b : stabilizer G x) : f (y, b) • x = y := by
    rw [show f (y, b) = r y * (b : G) from rfl, mul_smul, mem_stabilizer_iff.mp b.property]
    exact hr _ (ho hy)
  have hi : InjOn f (s ×ˢ t) := by
    rintro ⟨y, a⟩ hy ⟨z, b⟩ hz hh
    have ey : y = z := (hproj y hy.1 a).symm.trans ((congrArg (· • x) hh).trans (hproj z hz.1 b))
    subst z
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hh))
  have sub : K • (f '' (s ×ˢ t)) ⊆ f '' ((K • s) ×ˢ (L • t)) := by
    intro v hv
    obtain ⟨g, hg, _, ⟨⟨y, a⟩, hy, rfl⟩, rfl⟩ := mem_smul.mp hv
    have hcy : c g y ∈ L := ⟨(g, y), ⟨hg, hy.1⟩, rfl⟩
    refine ⟨(g • y, c g y • a), ⟨smul_mem_smul hg hy.1, smul_mem_smul hcy hy.2⟩, ?_⟩
    change r (g • y) * ((c g y : G) * (a : G)) = g * (r y * (a : G))
    rw [← mul_assoc, ← hc g y (ho hy.1), mul_assoc]
  have hf := (hk.smul hs).prod (hl.smul ht)
  refine ⟨_, (hs.prod ht).image f, ?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((ncard_le_ncard sub (hf.image f)).trans
    (ncard_image_le hf)))
  rw [hi.ncard_image, ncard_prod, ncard_prod, pow_two, pow_two, mul_mul_mul_comm k,
    mul_mul_mul_comm (k + 1)]
  exact Nat.mul_lt_mul_of_lt_of_lt he hb

private theorem factor_bound {m a b : ℕ} (hm : 0 < m)
    (h : (3 * m) ^ 2 * a < (3 * m + 1) ^ 2 * b) : m * (a - b) < b := by
  have hpos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  have hl : m * a < (m + 1) * b := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9 * m)
    rw [← mul_assoc, ← mul_assoc, show 9 * m * m = (3 * m) ^ 2 by ring]
    exact h.trans_le (Nat.mul_le_mul_right _ (by nlinarith))
  rw [Nat.mul_sub]
  rw [Nat.add_mul, one_mul] at hl
  omega

/-- Lift a Følner test to the acting group by taking representatives
times a finite set in one stabiliser. -/
theorem FoelnerCondition.of_stabilizers (h : FoelnerCondition G X)
    (ha : ∀ x : X, FoelnerCondition (stabilizer G x) (stabilizer G x)) :
    FoelnerCondition G G := by
  intro K hk n
  let L := insert (1 : G) K
  have hl : L.Finite := hk.insert _
  obtain ⟨x, s, hs, ho, he⟩ := h.small_smul_in_orbit hl (3 * (n + 1))
  obtain ⟨u, hu, hb⟩ := lift_small_smul hl _ (ha x) hs ho he
  have sub : u ⊆ L • u := fun y hy ↦ mem_smul.mpr ⟨1, mem_insert _ _, y, hy, one_smul G y⟩
  have hs' : K • u ⊆ L • u := smul_subset_smul (subset_insert _ _) Subset.rfl
  refine ⟨u, hu, lt_of_le_of_lt (Nat.mul_le_mul_left _
    (ncard_le_ncard (sdiff_subset_sdiff hs' Subset.rfl) (hl.smul hu).sdiff)) ?_⟩
  rw [ncard_sdiff sub hu]
  exact factor_bound (Nat.succ_pos _) hb

/-- An amenable action with amenable point stabilisers has amenable acting group. -/
theorem HasInvariantProbability.of_stabilizers (h : HasInvariantProbability G X)
    (ha : ∀ x : X, HasInvariantProbability (stabilizer G x) (stabilizer G x)) :
    HasInvariantProbability G G :=
  (h.foelnerCondition.of_stabilizers fun x ↦ (ha x).foelnerCondition).amenable

end MulAction
