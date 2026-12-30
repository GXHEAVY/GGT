/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndexMetric
public import GGT.Growth.WordSphere
public import GGT.Metric.Distortion

/-!
# Distortion in word metrics

**Sources.** Druţu and Kapovich,
[(8.12) and Proposition 8.98, pp. 285–286](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305),
and Davis and Olshanskii,
[Definition 1.2 and discussion, pp. 238–239](https://ems.press/content/serial-article-files/29732#page=2).
We use injective homomorphisms and distinguish the lower bound for
infinite groups from the upper bound for quasi-isometric embeddings.
-/

@[expose] public section

namespace Group.Generators

variable {G H K ι κ τ : Type*} [Group G] [Group H] [Group K]
  (P : Generators G ι) (Q : Generators H κ)

/-- The longest intrinsic length represented inside the finite ambient ball. -/
noncomputable def wordDistortion [Finite κ] (f : G →* H) (_hf : Function.Injective f)
    (r : ℕ) : ℕ :=
  sSup (P.wordLength '' (f ⁻¹' {y | Q.wordLength y ≤ r}))

variable [Finite κ] (f : G →* H) (hf : Function.Injective f)

theorem wordDistortion_max (r : ℕ) :
    ∃ x, Q.wordLength (f x) ≤ r ∧ P.wordLength x = P.wordDistortion Q f hf r := by
  have h : (f ⁻¹' {y | Q.wordLength y ≤ r}).Nonempty := ⟨1, by simp⟩
  exact (h.image P.wordLength).csSup_mem
    (((Q.finite_wordBall r).preimage hf.injOn).image P.wordLength)

theorem le_wordDistortion {r : ℕ} {x : G} (hx : Q.wordLength (f x) ≤ r) :
    P.wordLength x ≤ P.wordDistortion Q f hf r :=
  le_csSup (((Q.finite_wordBall r).preimage hf.injOn).image P.wordLength).bddAbove
    ⟨x, hx, rfl⟩

theorem wordDistortion_mono : Monotone (P.wordDistortion Q f hf) := by
  intro r s hrs
  obtain ⟨x, hx, h⟩ := P.wordDistortion_max Q f hf r
  rw [← h]
  exact P.le_wordDistortion Q f hf (hx.trans hrs)

@[simp] theorem wordDistortion_zero : P.wordDistortion Q f hf 0 = 0 := by
  obtain ⟨x, hx, h⟩ := P.wordDistortion_max Q f hf 0
  have he : x = 1 := hf ((Q.wordLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)).trans
    (map_one f).symm)
  rw [← h, he, wordLength_one]

/-- Every pair can be translated to a pair starting at the identity. -/
theorem distortion_eq_wordDistortion (r : ℕ) :
    let := P.normedGroup
    let := Q.normedGroup
    Metric.distortion f r = ENNReal.ofReal (P.wordDistortion Q f hf r) := by
  let := P.normedGroup
  let := Q.normedGroup
  apply le_antisymm
  · refine (Metric.distortion_le_iff (by positivity)).mpr ?_
    intro x y h
    change (Q.wordLength ((f x)⁻¹ * f y) : ℝ) ≤ (r : ℝ) at h
    rw [← map_inv, ← map_mul] at h
    exact Nat.cast_le.mpr (P.le_wordDistortion Q f hf (Nat.cast_le.mp h))
  · obtain ⟨x, hx, h⟩ := P.wordDistortion_max Q f hf r
    have hy : dist (f 1) (f x) ≤ (r : ℝ) := by
      change (Q.wordLength ((f 1)⁻¹ * f x) : ℝ) ≤ _
      simpa using hx
    have he := Metric.edist_le_distortion hy
    rw [edist_dist] at he
    change ENNReal.ofReal (P.wordLength ((1 : G)⁻¹ * x)) ≤ _ at he
    simpa only [inv_one, one_mul, h] using he

/-- The distortion of a composite is bounded by the composite of the distortions. -/
theorem wordDistortion_comp_le (S : Generators K τ) [Finite τ] (g : H →* K)
    (hg : Function.Injective g) (r : ℕ) :
    P.wordDistortion S (g.comp f) (hg.comp hf) r ≤
      P.wordDistortion Q f hf (Q.wordDistortion S g hg r) := by
  obtain ⟨x, hx, h⟩ := P.wordDistortion_max S (g.comp f) (hg.comp hf) r
  rw [← h]
  exact P.le_wordDistortion Q f hf (Q.le_wordDistortion S g hg (x := f x) hx)

/-- Finite groups give bounded distortion for every embedding. -/
theorem wordDistortion_bounded [Finite G] : ∃ M, ∀ r, P.wordDistortion Q f hf r ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range P.wordLength).bddAbove
  refine ⟨M, fun r ↦ ?_⟩
  obtain ⟨x, _, h⟩ := P.wordDistortion_max Q f hf r
  exact hM ⟨x, h⟩

variable [Finite ι]

/-- One common rescaling constant suffices. Exchange the two pairs for the reverse bound. -/
theorem wordDistortion_change {ι' κ' : Type*} [Finite ι'] [Finite κ']
    (P' : Generators G ι') (Q' : Generators H κ') :
    ∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤ c * P'.wordDistortion Q' f hf (c * r) := by
  obtain ⟨a, ha, hu⟩ := P'.exists_wordLength_comparison P
  obtain ⟨b, _, hv⟩ := Q.exists_wordLength_comparison Q'
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun r ↦ ?_⟩
  obtain ⟨x, hx, h⟩ := P.wordDistortion_max Q f hf r
  rw [← h]
  exact (hu x).1.trans (Nat.mul_le_mul (le_max_left _ _) (P'.le_wordDistortion Q' f hf
    ((hv (f x)).1.trans (Nat.mul_le_mul (le_max_right _ _) hx))))

theorem le_wordDistortion_of_infinite [Infinite G] :
    ∃ c : ℕ, 0 < c ∧ ∀ r, r ≤ P.wordDistortion Q f hf (c * r) := by
  obtain ⟨c, hc, h⟩ := P.exists_wordLength_map_le Q f
  refine ⟨c, hc, fun r ↦ ?_⟩
  obtain ⟨x, hx⟩ := P.exists_wordLength_eq r
  exact hx.ge.trans (P.le_wordDistortion Q f hf ((h x).trans_eq (congrArg (c * ·) hx)))

/-- The multiplicative lower comparison of Davis and Olshanskii detects infinitude. -/
theorem wordDistortion_lower_iff :
    (∃ c : ℕ, 0 < c ∧ ∀ r, r ≤ c * P.wordDistortion Q f hf (c * r)) ↔ Infinite G := by
  constructor
  · rintro ⟨c, _, h⟩
    rcases finite_or_infinite G with hG | hG
    · obtain ⟨M, hM⟩ := P.wordDistortion_bounded Q f hf
      exact (Nat.not_succ_le_self _ ((h (c * M + 1)).trans
        (Nat.mul_le_mul_left _ (hM _)))).elim
    · exact hG
  · intro hG
    obtain ⟨c, hc, h⟩ := P.le_wordDistortion_of_infinite Q f hf
    exact ⟨c, hc, fun r ↦ (h r).trans (Nat.le_mul_of_pos_left _ hc)⟩

/-- The additive error can be absorbed for every positive radius. -/
theorem isQuasiIsometricEmbedding_iff_wordDistortion :
    P.IsQuasiIsometricEmbedding Q f ↔ ∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤ c * r := by
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := h.wordLength_bounds
    refine ⟨c + c, by omega, fun r ↦ ?_⟩
    by_cases hr : r = 0
    · simp [hr]
    obtain ⟨x, hx, he⟩ := P.wordDistortion_max Q f hf r
    have hu := (h 1 x).2
    simp only [map_one, inv_one, one_mul] at hu
    rw [← he, add_mul]
    exact hu.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx)
      (Nat.le_mul_of_pos_right c (Nat.pos_of_ne_zero hr)))
  · rintro ⟨c, hc, h⟩
    obtain ⟨a, _, ha⟩ := P.exists_wordLength_map_le Q f
    let := P.normedGroup
    let := Q.normedGroup
    refine ⟨max a c, 0, by exact_mod_cast (show 1 ≤ max a c from hc.trans_le (le_max_right _ _)),
      le_rfl, fun x y ↦ ?_⟩
    change (Q.wordLength ((f x)⁻¹ * f y) : ℝ) ≤ _ * (P.wordLength (x⁻¹ * y) : ℝ) + 0 ∧
      (P.wordLength (x⁻¹ * y) : ℝ) ≤ _ * (Q.wordLength ((f x)⁻¹ * f y) : ℝ) + 0
    rw [← map_inv, ← map_mul, add_zero, add_zero]
    have hu := (ha (x⁻¹ * y)).trans (Nat.mul_le_mul_right _ (le_max_left a c))
    have hv := (P.le_wordDistortion Q f hf (x := x⁻¹ * y) le_rfl).trans
      ((h _).trans (Nat.mul_le_mul_right _ (le_max_right a c)))
    exact_mod_cast And.intro hu hv

theorem wordDistortion_finiteIndex [f.range.FiniteIndex] [Infinite G] :
    (∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤ c * r) ∧
    (∃ c : ℕ, 0 < c ∧ ∀ r, r ≤ P.wordDistortion Q f hf (c * r)) :=
  ⟨(P.isQuasiIsometricEmbedding_iff_wordDistortion Q f hf).mp
    (P.isQuasiIsometry_of_finiteIndex Q f hf).embedding,
    P.le_wordDistortion_of_infinite Q f hf⟩

end Group.Generators
