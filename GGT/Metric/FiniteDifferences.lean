/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FreeProduct
public import GGT.Metric.WordComparison

/-!
# Finite sets of differences and word metrics

**Source.** Martínez-Pedroza and Sánchez Saldaña,
[proof of Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8),
use coarse connectivity and then a coarse equivalence of subgroups.
Here a relation controls finite sets of differences. We produce a
generating set by closure induction and compare words along generator steps.
-/

@[expose] public section

namespace Group

open Set Subgroup

variable {G H ι κ : Type*} [Group G] [Group H]

/-- A finite set of input differences allows only finitely many output differences. -/
def ControlsDifferences (R : G → H → Prop) : Prop :=
  ∀ S : Set G, S.Finite → ∃ T : Set H, T.Finite ∧
    ∀ ⦃x y u v⦄, R x u → R y v → x⁻¹ * y ∈ S → u⁻¹ * v ∈ T

namespace ControlsDifferences

variable {R : G → H → Prop}

theorem fg (h : ControlsDifferences R) (hl : ∀ x, ∃ y, R x y)
    (hr : ∀ y, ∃ x, R x y) (hG : Group.FG G) : Group.FG H := by
  obtain ⟨S, hs, hfin⟩ := Group.fg_iff.mp hG
  obtain ⟨T, ht, hd⟩ := h _ (hfin.insert 1)
  refine Group.fg_iff.mpr ⟨T, top_unique ?_, ht⟩
  intro v _
  obtain ⟨a, ha⟩ := hr 1
  obtain ⟨b, hb⟩ := hr v
  have step (x g : G) (hg : g ∈ S) (u w : H) (hu : R x u) (hw : R (x * g) w) :
      u⁻¹ * w ∈ closure T :=
    subset_closure (hd hu hw (by rw [inv_mul_cancel_left]; exact mem_insert_of_mem 1 hg))
  have aux (z : G) (hz : z ∈ closure S) : ∀ w, R (a * z) w → w ∈ closure T := by
    induction hz using closure_induction_right with
    | one =>
      intro w hw
      rw [mul_one] at hw
      simpa using (subset_closure (hd ha hw (by simp)) : (1 : H)⁻¹ * w ∈ closure T)
    | mul_right x _ g hg ih =>
      intro w hw
      obtain ⟨u, hu⟩ := hl (a * x)
      rw [← mul_assoc] at hw
      simpa using (closure T).mul_mem (ih u hu) (step _ _ hg _ _ hu hw)
    | mul_inv_cancel x _ g hg ih =>
      intro w hw
      obtain ⟨u, hu⟩ := hl (a * x)
      rw [← mul_assoc] at hw
      have he := step _ _ hg _ u hw (by rwa [inv_mul_cancel_right])
      simpa using (closure T).mul_mem (ih u hu) ((closure T).inv_mem he)
  exact aux (a⁻¹ * b) (by rw [hs]; trivial) v (by simpa using hb)

theorem word_bound (h : ControlsDifferences R) (hl : ∀ x, ∃ y, R x y)
    (P : Generators G ι) [Finite ι] (Q : Generators H κ) :
    ∃ C : ℕ, ∀ ⦃x y u v⦄, R x u → R y v →
      Q.wordLength (u⁻¹ * v) ≤ C * P.wordLength (x⁻¹ * y) + C := by
  obtain ⟨T, ht, hd⟩ := h _ ((finite_range P.val).insert 1)
  obtain ⟨C, hc⟩ := (ht.image Q.wordLength).bddAbove
  choose f hf using hl
  have near {x u v} (hu : R x u) (hv : R x v) : Q.wordLength (u⁻¹ * v) ≤ C :=
    hc ⟨_, hd hu hv (by simp), rfl⟩
  have step (x i) : Q.wordLength ((f x)⁻¹ * f (x * P.val i)) ≤ C :=
    hc ⟨_, hd (hf x) (hf _) (by simp), rfl⟩
  refine ⟨C + C, fun x y u v hu hv ↦ ?_⟩
  have hxy := P.wordLength_le_of_steps Q f step x y
  have h₁ := (Q.wordLength_mul_le _ _).trans (Nat.add_le_add (near hu (hf x)) hxy)
  rw [mul_assoc, mul_inv_cancel_left] at h₁
  have h₂ := (Q.wordLength_mul_le _ _).trans (Nat.add_le_add h₁ (near (hf y) hv))
  rw [mul_assoc, mul_inv_cancel_left] at h₂
  rw [add_mul]
  omega

theorem isQuasiIsometry (h : ControlsDifferences R)
    (k : ControlsDifferences (fun y x ↦ R x y)) (hr : ∀ y, ∃ x, R x y)
    (P : Generators G ι) [Finite ι] (Q : Generators H κ) [Finite κ]
    {f : G → H} (hf : ∀ x, R x (f x)) : P.IsQuasiIsometry Q f := by
  obtain ⟨a, ha⟩ := h.word_bound (fun x ↦ ⟨_, hf x⟩) P Q
  obtain ⟨b, hb⟩ := k.word_bound hr Q P
  let C := max a b + 1
  have h₁ : a ≤ C := (le_max_left _ _).trans (Nat.le_succ _)
  have h₂ : b ≤ C := (le_max_right _ _).trans (Nat.le_succ _)
  refine P.isQuasiIsometry_of_bounds Q f (C := C) (R := C) (Nat.succ_pos _) (fun x y ↦ ?_) ?_
  · exact ⟨(ha (hf x) (hf y)).trans (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₁),
      (hb (hf x) (hf y)).trans (Nat.add_le_add (Nat.mul_le_mul_right _ h₂) h₂)⟩
  intro y
  obtain ⟨x, hx⟩ := hr y
  exact ⟨x, (ha (hf x) hx).trans (by simpa using h₁)⟩

end ControlsDifferences

end Group
