/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordSphere
public import GGT.Ends.OneEnded
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Bounded spheres obstruct one end

**Sources.** Tointon and Yadin, [§2](https://arxiv.org/pdf/1608.03727#page=2)
and Scott and Swarup, [§2](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25).
Use the small spheres of the first argument with the almost invariant
subset criterion of the second. We take a limit of translated balls.
-/

public section

open Filter Set

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

private theorem almost_invariant_of_step {S : Set G}
    (hs : ∀ g, P.wordLength g ≤ 1 → ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S)
    (g : G) : ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S := by
  suffices ∀ n : ℕ, ∀ u : G, P.wordLength u ≤ n →
      ∀ᶠ x in cofinite, x * u ∈ S ↔ x ∈ S from this _ g le_rfl
  intro n
  induction n with
  | zero => exact fun u hu ↦ hs u (hu.trans (by decide))
  | succ n ih =>
    intro u hu
    obtain ⟨v, w, hv, hw, rfl⟩ := P.wordLength_le_add_iff.mp hu
    have hi : Function.Injective (fun x : G ↦ x * v) := fun _ _ he ↦ mul_right_cancel he
    filter_upwards [ih v hv, hi.tendsto_cofinite.eventually (hs w hw)] with x hx hy
    rw [← mul_assoc]
    exact hy.trans hx

private theorem limit_small {α : Type*} {s : ℕ → Set α} {C : ℕ}
    (h : ∀ n, (s n).Finite ∧ (s n).ncard ≤ C) :
    {x | ∀ᶠ n in (hyperfilter ℕ).toFilter, x ∈ s n}.Finite := by
  by_contra hi
  obtain ⟨t, ht, hf, hn⟩ := Set.Infinite.exists_subset_ncard_eq hi (C + 1)
  obtain ⟨n, he⟩ := ((eventually_all_finite hf).mpr fun x hx ↦ ht hx).exists
  have := (ncard_le_ncard (show t ⊆ s n from fun x hx ↦ he x hx) (h n).1).trans (h n).2
  omega

variable [Finite ι]

private theorem limit_almost_invariant (a : ℕ → G) (r : ℕ → ℕ) {C : ℕ}
    (hc : ∀ n, (P.wordSphere (r n + 1)).ncard ≤ C) :
    let S := {x | ∀ᶠ n in (hyperfilter ℕ).toFilter, P.wordLength (a n * x) ≤ r n}
    ∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S := by
  intro S
  let B (n : ℕ) := (a n * ·) ⁻¹' P.wordSphere (r n + 1)
  let T := {x | ∀ᶠ n in (hyperfilter ℕ).toFilter, x ∈ B n}
  have ht : T.Finite := by
    apply limit_small (s := B) (C := C)
    intro n
    have hi : Function.Injective (a n * ·) := fun _ _ h ↦ mul_left_cancel h
    have hf := (P.finite_wordSphere (r n + 1)).preimage hi.injOn
    refine ⟨hf, ?_⟩
    rw [← ncard_image_of_injective _ hi]
    exact (ncard_le_ncard (image_preimage_subset _ _) (P.finite_wordSphere _)).trans (hc n)
  have step (x g : G) (hx : x ∈ S) (hg : P.wordLength g ≤ 1) (hn : x * g ∉ T) :
      x * g ∈ S := by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro he
    apply hn
    filter_upwards [show ∀ᶠ n in (hyperfilter ℕ).toFilter,
      P.wordLength (a n * x) ≤ r n from hx, he] with n h₁ h₂
    change P.wordLength (a n * (x * g)) = r n + 1
    have hm := P.wordLength_mul_le (a n * x) g
    rw [mul_assoc] at hm
    omega
  apply P.almost_invariant_of_step
  intro g hg
  have hi : Function.Injective (fun x : G ↦ x * g) := fun _ _ he ↦ mul_right_cancel he
  have he : ∀ᶠ x in cofinite, x ∉ T := mem_cofinite.mpr (show Tᶜᶜ.Finite by simpa using ht)
  filter_upwards [he, hi.tendsto_cofinite.eventually he] with x hx hy
  refine ⟨fun h ↦ ?_, fun h ↦ step x g h hg hy⟩
  simpa using step (x * g) g⁻¹ h (by simpa using hg) (by simpa using hx)

omit [Finite ι] in
private theorem infinite_of_meets_spheres {S : Set G}
    (hs : ∀ m : ℕ, 0 < m → ∃ x ∈ P.wordSphere m, x ∈ S) : S.Infinite := by
  intro hf
  obtain ⟨m, hm⟩ := (hf.image P.wordLength).bddAbove
  obtain ⟨x, hx, he⟩ := hs (m + 1) (Nat.succ_pos _)
  exact (Nat.not_succ_le_self m) ((show P.wordLength x = m + 1 from hx) ▸
    hm (mem_image_of_mem _ he) : m + 1 ≤ m)

/-- A sequence of uniformly small spheres escaping to infinity yields
a nontrivial almost invariant set for right translations. -/
theorem almost_invariant_of_small_spheres [Infinite G] {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, (P.wordSphere (r + 1)).ncard ≤ C) :
    ∃ S : Set G, S.Infinite ∧ Sᶜ.Infinite ∧
      ∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S := by
  choose r hr hc using h
  choose a _ ha using fun n ↦ P.exists_midpoint_cut (r n)
  let S := {x | ∀ᶠ n in (hyperfilter ℕ).toFilter, P.wordLength (a n * x) ≤ r n}
  have hev (m : ℕ) : ∀ᶠ n in (hyperfilter ℕ).toFilter, m ≤ r n :=
    ((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn ↦
      hn.trans (hr n)
  refine ⟨S, P.infinite_of_meets_spheres ?_, P.infinite_of_meets_spheres ?_,
    P.limit_almost_invariant a r hc⟩
  · intro m hm
    exact (Ultrafilter.eventually_exists_mem_iff (P.finite_wordSphere m)).mp
      ((hev m).mono fun n hn ↦ (ha n m hn hm).1)
  · intro m hm
    obtain ⟨x, hx, he⟩ := (Ultrafilter.eventually_exists_mem_iff (P.finite_wordSphere m)
      (P := fun x n ↦ ¬P.wordLength (a n * x) ≤ r n)).mp
        ((hev m).mono fun n hn ↦ (ha n m hn hm).2)
    exact ⟨x, hx, Ultrafilter.eventually_not.mp he⟩

theorem not_oneEnded_of_small_spheres [Infinite G] {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, (P.wordSphere (r + 1)).ncard ≤ C) : ¬OneEnded G := by
  obtain ⟨S, hi, hc, hs⟩ := P.almost_invariant_of_small_spheres h
  exact fun he ↦ (he.finite_or_cofinite hs).elim hi hc

end Group.Generators
