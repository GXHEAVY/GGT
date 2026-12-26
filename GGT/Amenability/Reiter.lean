/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Foelner
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Finite Reiter tests for actions

**Source.** Valette,
[Theorem 2.3](https://users.fuw.edu.pl/~psoltan/pdf/Affine%20isometric%20actions%20on%20Hilbert%20spaces%20and%20amenability.pdf#page=6)
states the L² criterion for the left regular representation of a locally compact group.
We use finite real vectors on an arbitrary set with a group action. The converse
uses the paradoxical decomposition supplied by failure of the Følner condition.
-/

@[expose] public section

namespace MulAction

open Set
open scoped Pointwise symmDiff

/-- Finite real unit vectors with arbitrarily small ℓ² displacement under
a prescribed finite set of left translations. Both norms are squared. -/
def ReiterTwo (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ K : Set G, K.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ f : X → ℝ, (Function.support f).Finite ∧ (∑' x, f x ^ 2) = 1 ∧
      ∀ g ∈ K, (∑' x, (f (g⁻¹ • x) - f x) ^ 2) < ε ^ 2

variable {G X : Type*} [Group G] [MulAction G X]

private theorem mass_on {s : Set X} (hs : s.Finite) (f : X → ℝ) (c : ℝ)
    (hin : ∀ x ∈ s, f x = c) (hout : ∀ x ∉ s, f x = 0) :
    (∑' x, f x) = s.ncard * c := by
  rw [tsum_eq_sum (s := hs.toFinset) (fun x hx ↦ hout x (by simpa using hx)),
    Finset.sum_congr rfl (show ∀ x ∈ hs.toFinset, f x = c from
      fun x hx ↦ hin x (hs.mem_toFinset.mp hx)), Finset.sum_const, nsmul_eq_mul,
    ncard_eq_toFinset_card s hs]

/-- Use the normalised indicator of a Følner set. -/
theorem FoelnerCondition.reiterTwo (h : FoelnerCondition G X) : ReiterTwo G X := by
  classical
  intro K hk ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε ^ 2)
  obtain ⟨s, hs, hb⟩ := h K hk n
  have hp : (0 : ℝ) < s.ncard :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hb)
  let c := (Real.sqrt s.ncard)⁻¹
  have hc : c ^ 2 = (s.ncard : ℝ)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hp.le]
  let f (x : X) := if x ∈ s then c else 0
  refine ⟨f, hs.subset ?_, ?_, ?_⟩
  · intro x hx
    by_contra hxs
    exact hx (ite_eq_right hxs)
  · rw [mass_on hs _ (c ^ 2) (fun x hx ↦ by simp [f, hx])
      (fun x hx ↦ by simp [f, hx]), hc, mul_inv_cancel₀ hp.ne']
  · intro g hg
    have hf : ((g • s) ∆ s).Finite := hs.smul_set.symmDiff hs
    rw [mass_on hf _ (c ^ 2), hc, ← div_eq_mul_inv, div_lt_iff₀ hp]
    · have hsd : (((g • s) ∆ s).ncard : ℝ) ≤ 2 * (K • s \ s).ncard := by
        exact_mod_cast ncard_smul_symmDiff_le hk hs hg
      have hnb : ((n : ℝ) + 1) * (K • s \ s).ncard < s.ncard := by exact_mod_cast hb
      have hε' : 0 < ε ^ 2 := by positivity
      have hn' := (div_lt_iff₀ hε').mp hn
      refine hsd.trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hnb hε'))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · intro x hx
      simp only [mem_symmDiff, mem_smul_set_iff_inv_smul_mem] at hx
      rcases hx with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [f, ha, hb]
    · intro x hx
      simp only [mem_symmDiff, mem_smul_set_iff_inv_smul_mem] at hx
      have he : g⁻¹ • x ∈ s ↔ x ∈ s := by tauto
      simp [f, he]

private theorem summable_sq {f : X → ℝ} (hf : (Function.support f).Finite) :
    Summable fun x ↦ f x ^ 2 := by
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro x hx
  have he : f x = 0 := by simpa [Function.mem_support] using hx
  simp [he]

/-- A matching of two copies by moves in K forces a definite total displacement
for every finitely supported unit vector. -/
theorem displacement_of_matching (e : Bool × X ≃ X) (K : Finset G)
    (he : ∀ p, ∃ g ∈ K, e p = g • p.2) {f : X → ℝ}
    (hf : (Function.support f).Finite) (hu : (∑' x, f x ^ 2) = 1) :
    1 ≤ 12 * ∑ g ∈ K, ∑' x, (f (g • x) - f x) ^ 2 := by
  classical
  let s := hf.toFinset
  let T := (Finset.univ : Finset Bool) ×ˢ s
  let D (x : X) := ∑ g ∈ K, (f (g • x) - f x) ^ 2
  have hs : ∑ x ∈ s, f x ^ 2 = 1 := by
    rw [← hu]
    symm
    apply tsum_eq_sum
    intro x hx
    have : f x = 0 := by simpa [s, Function.mem_support] using hx
    simp [this]
  have hT : ∑ p ∈ T, f (e p) ^ 2 ≤ 1 := by
    rw [← hu, ← Finset.sum_image (f := fun x ↦ f x ^ 2) e.injective.injOn]
    exact (summable_sq hf).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hD : ∑ x ∈ s, D x ≤ ∑ g ∈ K, ∑' x, (f (g • x) - f x) ^ 2 := by
    unfold D
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    apply Summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    apply summable_sq (f := fun x ↦ f (g • x) - f x)
    apply ((hf.preimage (MulAction.injective g).injOn).union hf).subset
    intro x hx
    by_contra hn
    simp only [mem_union, mem_preimage, Function.mem_support, not_or, not_not] at hn
    exact hx (sub_eq_zero.mpr (hn.1.trans hn.2.symm))
  have hpt (p : Bool × X) : 2 * f p.2 ^ 2 ≤ 3 * f (e p) ^ 2 + 6 * D p.2 := by
    obtain ⟨g, hg, hg'⟩ := he p
    have hd : (f (g • p.2) - f p.2) ^ 2 ≤ D p.2 :=
      Finset.single_le_sum (f := fun a ↦ (f (a • p.2) - f p.2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hg
    rw [hg']
    linarith [sq_nonneg (2 * f p.2 - 3 * f (g • p.2))]
  have hsum := Finset.sum_le_sum (s := T) (fun p _ ↦ hpt p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have twice (u : X → ℝ) : ∑ p ∈ T, u p.2 = 2 * ∑ x ∈ s, u x := by
    rw [Finset.sum_product]
    simp
  rw [twice (fun x ↦ f x ^ 2), twice D, hs] at hsum
  linarith

/-- The paradoxical alternative turns the displacement bound into Følner sets. -/
theorem ReiterTwo.foelnerCondition (h : ReiterTwo G X) : FoelnerCondition G X := by
  classical
  by_contra hf
  obtain ⟨e, K, hk, he⟩ := isParadoxical_of_not_foelnerCondition hf
  let t := hk.toFinset
  let a : ℝ := 12 * (t.card + 1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨f, hs, hu, hd⟩ := h K⁻¹ hk.inv (Real.sqrt a⁻¹) (by positivity)
  have hlow := displacement_of_matching e t (by simpa [t] using he) hs hu
  have hupper : ∑ g ∈ t, ∑' x, (f (g • x) - f x) ^ 2 ≤ ∑ _g ∈ t, a⁻¹ := by
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hg' : g⁻¹ ∈ K⁻¹ := by simpa using hk.mem_toFinset.mp hg
    simpa only [inv_inv, Real.sq_sqrt (inv_pos.mpr ha).le] using (hd _ hg').le
  rw [Finset.sum_const, nsmul_eq_mul] at hupper
  have hlt : 12 * ((t.card : ℝ) * a⁻¹) < 1 := by
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one ha]
    unfold a
    linarith
  linarith

theorem amenable_iff_reiterTwo : HasInvariantProbability G X ↔ ReiterTwo G X :=
  ⟨fun h ↦ h.foelnerCondition.reiterTwo, fun h ↦ h.foelnerCondition.amenable⟩

end MulAction
