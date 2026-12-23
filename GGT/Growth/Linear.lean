/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.SmallSpheres
public import GGT.Amenability.Ends
public import GGT.Amenability.Geometric
public import GGT.Growth.Degree

/-!
# Linear growth and two ends

**Source.** Tointon and Yadin, *Horofunctions on graphs of linear growth*,
[Theorem 1.2](https://arxiv.org/pdf/1608.03727#page=1).
Their argument uses horofunctions. Here small spheres rule out one end by
almost invariance, and more than two ends by vertex expansion.
-/

public section

namespace Group.Generators

open SimpleGraph Set MulAction

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]

omit [Finite ι] in
theorem infinite_of_positive_degree {d : ℕ} (hd : 0 < d)
    (h : HasPolynomialGrowthOfDegree P.wordGrowth d) : Infinite G := by
  obtain ⟨a, _, _, _, hh⟩ := h
  rw [← not_finite_iff_infinite]
  intro hf
  let r := a * Nat.card G + 1
  have hr : 0 < r := Nat.succ_pos _
  have hb : P.wordGrowth r ≤ Nat.card G := by
    rw [← ncard_univ]
    exact ncard_le_ncard (subset_univ _) finite_univ
  have h₁ : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right hr hd
  have := h₁.trans ((hh r hr).1.trans (Nat.mul_le_mul_left a hb))
  unfold r at this
  omega

theorem linear_of_virtuallyCyclic [Infinite G] [IsVirtuallyCyclic G] :
    HasPolynomialGrowthOfDegree P.wordGrowth 1 := by
  obtain ⟨f, hi, hf⟩ := IsVirtuallyCyclic.exists_int_embedding (G := G)
  let e := (AddEquiv.funUnique (Fin 1) ℤ).toMultiplicative
  exact P.polynomialGrowth_of_lattice_subgroup f.range (e.trans (MonoidHom.ofInjective hi))

theorem degree_zero_iff_finite : HasPolynomialGrowthOfDegree P.wordGrowth 0 ↔ Finite G := by
  constructor
  · rintro ⟨_, b, _, hb, hh⟩
    by_contra! hi
    have h : P.wordGrowth b ≤ b := by simpa using (hh b hb).2
    exact (P.radius_lt_wordGrowth b).not_ge h
  · intro h
    refine ⟨1, Nat.card G, Nat.one_pos, Nat.card_pos, fun r _ ↦ ?_⟩
    rw [pow_zero, one_mul, mul_one, ← ncard_univ]
    exact ⟨P.wordGrowth_pos _, ncard_le_ncard (subset_univ _) finite_univ⟩

variable [Infinite G]

theorem amenable_of_small_spheres {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, (P.wordSphere (r + 1)).ncard ≤ C) : HasInvariantProbability G G := by
  by_contra hn
  obtain ⟨k, _, hk⟩ := P.not_amenable_iff_cayley_expansion.mp hn
  obtain ⟨r, hr, he⟩ := h (C * k)
  let B := {g | P.wordLength g ≤ r}
  have hb : B.Finite := P.finite_wordBall r
  have sub : (mulCayley (range P.val)).externalBoundary B ⊆ P.wordSphere (r + 1) := by
    intro y hy
    obtain ⟨⟨x, hx, ha⟩, ho⟩ := mem_externalBoundary.mp hy
    have ht := P.mulCayley_connected.dist_triangle (u := 1) (v := x) (w := y)
    rw [dist_eq_one_iff_adj.mpr ha, P.mulCayley_dist, P.mulCayley_dist] at ht
    simp only [inv_one, one_mul] at ht
    change P.wordLength x ≤ r at hx
    change ¬P.wordLength y ≤ r at ho
    change P.wordLength y = r + 1
    omega
  have hu := hk hb.toFinset
  rw [hb.coe_toFinset, ← ncard_eq_toFinset_card B hb] at hu
  have hl := (ncard_le_ncard sub (P.finite_wordSphere _)).trans he
  exact (P.radius_lt_wordGrowth r).not_ge ((hu.trans (Nat.mul_le_mul_right k hl)).trans hr)

theorem two_ends_of_small_spheres {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, (P.wordSphere (r + 1)).ncard ≤ C) :
    Nat.card (mulCayley (range P.val)).end = 2 := by
  let := P.mulCayley_locallyFinite
  rcases subsingleton_or_nontrivial (mulCayley (range P.val)).end with hs | hs
  · exact (P.not_oneEnded_of_small_spheres h (P.oneEnded_iff.mpr
      (Nat.card_eq_one_iff_unique.mpr ⟨hs, P.mulCayley_connected.exists_end⟩))).elim
  exact (P.amenable_iff_two_ends hs).mp (P.amenable_of_small_spheres h)

/-- A linear upper bound at arbitrarily large radii suffices. -/
theorem virtuallyCyclic_of_linear {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, P.wordGrowth r ≤ C * r) : IsVirtuallyCyclic G :=
  (P.card_ends_eq_two_iff.mp (P.two_ends_of_small_spheres (P.small_spheres_of_linear h))).2

omit [Infinite G] in
theorem linear_iff_two_ends :
    HasPolynomialGrowthOfDegree P.wordGrowth 1 ↔ Nat.card (mulCayley (range P.val)).end = 2 := by
  constructor
  · intro h
    have := P.infinite_of_positive_degree Nat.one_pos h
    obtain ⟨_, b, _, _, hh⟩ := h
    apply P.two_ends_of_small_spheres
    apply P.small_spheres_of_linear (C := b)
    intro n
    exact ⟨n + 1, Nat.le_succ _, by simpa using (hh (n + 1) (Nat.succ_pos n)).2⟩
  · intro h
    obtain ⟨hi, hv⟩ := P.card_ends_eq_two_iff.mp h
    exact P.linear_of_virtuallyCyclic

omit [Infinite G] in
theorem linear_iff_infinite_virtuallyCyclic :
    HasPolynomialGrowthOfDegree P.wordGrowth 1 ↔ Infinite G ∧ IsVirtuallyCyclic G :=
  P.linear_iff_two_ends.trans P.card_ends_eq_two_iff

omit [Infinite G] in
theorem oneEnded_of_polynomialGrowth {d : ℕ} (hd : 1 < d)
    (h : HasPolynomialGrowthOfDegree P.wordGrowth d) : OneEnded G := by
  have := P.infinite_of_positive_degree (Nat.zero_lt_of_lt hd) h
  let := P.mulCayley_locallyFinite
  rcases subsingleton_or_nontrivial (mulCayley (range P.val)).end with hs | hs
  · exact P.oneEnded_iff.mpr
      (Nat.card_eq_one_iff_unique.mpr ⟨hs, P.mulCayley_connected.exists_end⟩)
  have ha := P.amenable_of_subexponential_growth h.subexponential
  have he := P.linear_iff_two_ends.mpr ((P.amenable_iff_two_ends hs).mp ha)
  exact (hd.ne (he.unique h P.wordGrowth_mono P.wordGrowth_pos)).elim

/-- Outside the virtually cyclic case the spheres themselves tend to infinity. -/
theorem tendsto_wordSphere_of_not_virtuallyCyclic (h : ¬IsVirtuallyCyclic G) :
    Filter.Tendsto (fun n ↦ (P.wordSphere n).ncard) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro C
  by_contra hn
  apply h
  apply (P.card_ends_eq_two_iff.mp (P.two_ends_of_small_spheres (C := C) ?_)).2
  rw [Filter.eventually_atTop] at hn
  push Not at hn
  intro n
  obtain ⟨_ | r, hr, he⟩ := hn (n + 1)
  · omega
  exact ⟨r, by omega, he.le⟩

end Group.Generators
