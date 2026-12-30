/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Comparison
public import GGT.Growth.WordDistortion
public import GGT.Metric.Commensurability
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Subgroup distortion after dividing out a finite normal subgroup

**Source.** Druţu and Kapovich,
[Proposition 8.98(4), p. 286](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=306).
We take the image in the quotient. The affine comparison always works.
For the [multiplicative comparison](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=22)
we isolate the case of a nontrivial subgroup with trivial image.
-/

@[expose] public section

/-- At positive radii a single positive value suffices to absorb both additive errors. -/
theorem GrowthLE.mul_bound_of_pos {v w : ℕ → ℕ} (h : GrowthLE v w)
    (hv : v 0 = 0) (hw : Monotone w) (hp : ∃ t, 0 < w t) :
    ∃ c : ℕ, 0 < c ∧ ∀ r, v r ≤ c * w (c * r) := by
  obtain ⟨a, b, ha, _, h⟩ := h
  obtain ⟨t, ht⟩ := hp
  refine ⟨a + b + t, by omega, fun r ↦ ?_⟩
  by_cases hr : r = 0
  · simp [hr, hv]
  have hbr := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hr)
  have htr := Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero hr)
  have h₁ : a * r + b ≤ (a + b + t) * r := by rw [add_mul, add_mul]; omega
  have h₂ : t ≤ (a + b + t) * r := by rw [add_mul]; omega
  refine (h r).trans (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right (a + b) t)))
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hw h₁))
    (Nat.le_mul_of_pos_right _ (ht.trans_le (hw h₂)))

namespace Group.Generators

variable {G H G' H' ι κ ι' κ' : Type*} [Group G] [Group H] [Group G'] [Group H']
  (P : Generators G ι) (Q : Generators H κ) (P' : Generators G' ι') (Q' : Generators H' κ')
  [Finite κ] [Finite κ'] (f : G →* H) (hf : Function.Injective f)
  (g : G' →* H') (hg : Function.Injective g)

theorem wordDistortion_pos_iff :
    (∃ r, 0 < P.wordDistortion Q f hf r) ↔ Nontrivial G := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨x, _, hx⟩ := P.wordDistortion_max Q f hf r
    exact ⟨x, 1, fun he ↦ by simp [← hx, he] at h⟩
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact ⟨Q.wordLength (f x), (Nat.pos_of_ne_zero (mt P.wordLength_eq_zero_iff.mp hx)).trans_le
      (P.le_wordDistortion Q f hf le_rfl)⟩

/-- Given affine domination, the multiplicative bound fails exactly in a total collapse. -/
theorem wordDistortion_mul_iff
    (h : GrowthLE (P.wordDistortion Q f hf) (P'.wordDistortion Q' g hg)) :
    (∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤ c * P'.wordDistortion Q' g hg (c * r)) ↔
      (Nontrivial G → Nontrivial G') := by
  rw [← P.wordDistortion_pos_iff Q f hf, ← P'.wordDistortion_pos_iff Q' g hg]
  constructor
  · rintro ⟨c, _, h⟩ ⟨r, hr⟩
    exact ⟨c * r, Nat.pos_of_ne_zero fun he ↦ by
      have := hr.trans_le (h r)
      simp [he] at this⟩
  · intro k
    by_cases hp : ∃ r, 0 < P.wordDistortion Q f hf r
    · exact h.mul_bound_of_pos (P.wordDistortion_zero Q f hf)
        (P'.wordDistortion_mono Q' g hg) (k hp)
    · push Not at hp
      exact ⟨1, by decide, fun r ↦ (hp r).trans (Nat.zero_le _)⟩

variable [Finite ι] [Finite ι']

/-- Compare a subgroup with its image in a commuting square of finite-kernel projections. -/
theorem wordDistortion_finiteKer (p : G →* G') (q : H →* H')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    [Finite p.ker] [Finite q.ker] (comm : ∀ x, g (p x) = q (f x)) :
    GrowthEquiv (P.wordDistortion Q f hf) (P'.wordDistortion Q' g hg) := by
  obtain ⟨a, ha, A⟩ := (P.isQuasiIsometry_of_finite_ker P' p hp).embedding.wordLength_bounds
  obtain ⟨b, _, B⟩ := (Q.isQuasiIsometry_of_finite_ker Q' q hq).embedding.wordLength_bounds
  have hu (x : G) := A 1 x
  have hv (x : H) := B 1 x
  simp only [map_one, inv_one, one_mul] at hu hv
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  have ac : a ≤ c := le_max_left _ _
  have bc : b ≤ c := le_max_right _ _
  constructor
  · refine ⟨c, c, hc, hc, fun r ↦ ?_⟩
    obtain ⟨x, hx, he⟩ := P.wordDistortion_max Q f hf r
    rw [← he]
    refine (hu x).2.trans (Nat.add_le_add (Nat.mul_le_mul ac
      (P'.le_wordDistortion Q' g hg ?_)) ac)
    rw [comm]
    exact (hv _).1.trans (Nat.add_le_add (Nat.mul_le_mul bc hx) bc)
  · refine ⟨c, c, hc, hc, fun r ↦ ?_⟩
    obtain ⟨y, hy, he⟩ := P'.wordDistortion_max Q' g hg r
    obtain ⟨x, rfl⟩ := hp y
    rw [comm] at hy
    rw [← he]
    exact (hu x).1.trans (Nat.add_le_add (Nat.mul_le_mul ac (P.le_wordDistortion Q f hf
      ((hv _).2.trans (Nat.add_le_add (Nat.mul_le_mul bc hy) bc)))) ac)

open QuotientGroup

/-- Use the kernel of the restricted projection, even when the normal subgroup
is not contained in the given subgroup. -/
theorem wordDistortion_quotient (N : Subgroup H) [N.Normal] [Finite N]
    (R : Generators (G ⧸ ((mk' N).comp f).ker) ι') (S : Generators (H ⧸ N) κ') :
    GrowthEquiv (P.wordDistortion Q f hf)
      (R.wordDistortion S (kerLift ((mk' N).comp f)) (kerLift_injective _)) := by
  let F := (mk' N).comp f
  have : Finite (mk' N).ker := by rw [ker_mk']; infer_instance
  have : Finite F.ker :=
    Finite.of_injective (fun x : F.ker ↦ (⟨f x, x.property⟩ : (mk' N).ker))
      (fun _ _ he ↦ Subtype.ext (hf (congrArg Subtype.val he)))
  have : Finite (mk' F.ker).ker := by rw [ker_mk']; infer_instance
  exact P.wordDistortion_finiteKer Q R S f hf (kerLift F) (kerLift_injective F)
    (mk' F.ker) (mk' N) (mk'_surjective _) (mk'_surjective _) (fun x ↦ kerLift_mk F x)

/-- For the two multiplicative bounds the only obstruction is loss of nontriviality. -/
theorem wordDistortion_finiteKer_iff (p : G →* G') (q : H →* H')
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    [Finite p.ker] [Finite q.ker] (comm : ∀ x, g (p x) = q (f x)) :
    ((∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤ c * P'.wordDistortion Q' g hg (c * r)) ∧
     (∃ d : ℕ, 0 < d ∧ ∀ r, P'.wordDistortion Q' g hg r ≤ d * P.wordDistortion Q f hf (d * r))) ↔
      (Nontrivial G → Nontrivial G') := by
  have h := P.wordDistortion_finiteKer Q P' Q' f hf g hg p q hp hq comm
  rw [P.wordDistortion_mul_iff Q P' Q' f hf g hg h.1,
    P'.wordDistortion_mul_iff Q' P Q g hg f hf h.2]
  exact and_iff_left fun h' ↦ by
    obtain ⟨y, z, hyz⟩ := h'.exists_pair_ne
    obtain ⟨x, rfl⟩ := hp y
    obtain ⟨w, rfl⟩ := hp z
    exact ⟨x, w, fun e ↦ hyz (congrArg p e)⟩

end Group.Generators
