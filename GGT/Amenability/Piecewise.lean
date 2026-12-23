/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.InvariantProbability

/-!
# Invariant probabilities and finite partitions into translations

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Theorems 7 and 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
An injection given by finitely many group elements preserves mass. This rules
out injecting two copies of the space into one by such moves.
-/

public section

open Set
open scoped Pointwise ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- A finitely additive invariant function also respects injections given
piecewise by a finite family of translations. -/
theorem mass_image_eq_of_piecewise_smul {m : Set X → ℝ≥0∞}
    (hadd : ∀ s t, Disjoint s t → m (s ∪ t) = m s + m t)
    (hinv : ∀ (g : G) (s : Set X), m (g • s) = m s)
    {f : X → X} (hi : Function.Injective f) {K : Set G} (hk : K.Finite)
    (s : Set X) (hs : ∀ x ∈ s, ∃ g ∈ K, f x = g • x) : m (f '' s) = m s := by
  induction K, hk using Set.Finite.induction_on generalizing s with
  | empty =>
    have he : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by simpa using hs x hx
    simp [he]
  | @insert g K _ _ ih =>
    let t := {x ∈ s | f x = g • x}
    have ht : t ⊆ s := fun _ h ↦ h.1
    have hrest : m (f '' (s \ t)) = m (s \ t) := by
      apply ih
      rintro x ⟨hx, ho⟩
      obtain ⟨u, hu, he⟩ := hs x hx
      exact ⟨u, (mem_insert_iff.mp hu).resolve_left (fun h ↦ ho ⟨hx, h ▸ he⟩), he⟩
    have hpiece : f '' t = g • t :=
      Set.EqOn.image_eq (f₂ := fun x ↦ g • x) (fun _ hx ↦ hx.2)
    have hd : Disjoint t (s \ t) := Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h
    calc
      m (f '' s) = m (f '' (t ∪ (s \ t))) := by rw [union_sdiff_cancel ht]
      _ = m t + m (s \ t) := by
        rw [image_union, hadd _ _ (disjoint_image_of_injective hi hd), hpiece, hinv, hrest]
      _ = m s := by rw [← hadd _ _ hd, union_sdiff_cancel ht]

/-- The two disjoint images would both have mass one. -/
theorem HasInvariantProbability.no_two_copies (h : HasInvariantProbability G X)
    {f : Bool × X → X} (hi : Function.Injective f) {K : Set G} (hk : K.Finite)
    (hm : ∀ p, ∃ g ∈ K, f p = g • p.2) : False := by
  obtain ⟨m, h1, hadd, hinv⟩ := h
  let F (b : Bool) (x : X) := f (b, x)
  have mass (b : Bool) : m (range (F b)) = 1 := by
    have hfi : Function.Injective (F b) := fun _ _ he ↦ congrArg Prod.snd (hi he)
    rw [← image_univ, mass_image_eq_of_piecewise_smul hadd hinv hfi hk _
      (fun x _ ↦ hm (b, x)), h1]
  have hd : Disjoint (range (F false)) (range (F true)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact (by decide : true ≠ false) (congrArg Prod.fst (hi he))
  have hle (s : Set X) : m s ≤ 1 := by
    have he := hadd s sᶜ disjoint_compl_right
    rw [union_compl_self, h1] at he
    exact le_self_add.trans_eq he.symm
  have he := (hadd _ _ hd).symm.trans_le (hle _)
  rw [mass, mass, one_add_one_eq_two] at he
  exact ENNReal.one_lt_two.not_ge he

end MulAction
