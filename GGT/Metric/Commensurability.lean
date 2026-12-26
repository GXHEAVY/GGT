/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WordComparison

/-!
# Weak commensurability and quasi-isometry

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.6 and Corollary 4.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=117).
We compare quotients directly by lifting shortest words. This avoids requiring
an action on a quasi-geodesic space.
-/

@[expose] public section

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

/-- Abstract commensurability requires no common ambient group. -/
def Commensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H), A.FiniteIndex ∧ B.FiniteIndex ∧ Nonempty (A ≃* B)

/-- Finite-index subgroups become isomorphic after dividing out finite normal subgroups. -/
def WeaklyCommensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H), A.FiniteIndex ∧ B.FiniteIndex ∧
    ∃ (N : Subgroup A) (M : Subgroup B) (_ : N.Normal) (_ : M.Normal),
      Finite N ∧ Finite M ∧ Nonempty ((A ⧸ N) ≃* (B ⧸ M))

theorem Commensurable.weaklyCommensurable (h : Commensurable G H) :
    WeaklyCommensurable G H := by
  obtain ⟨A, B, ha, hb, ⟨e⟩⟩ := h
  exact ⟨A, B, ha, hb, ⊥, ⊥, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(QuotientGroup.quotientBot.trans e).trans QuotientGroup.quotientBot.symm⟩⟩

/-- Adjoin a finite set of coset representatives for the reverse implication. -/
theorem fg_finiteIndex_iff (A : Subgroup G) [A.FiniteIndex] : FG A ↔ FG G := by
  refine ⟨fun ha ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨R, hR, _⟩ := A.exists_isComplement_right 1
  have h : A ⊔ Subgroup.closure R = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨a, r⟩, rfl⟩ := (hR.existsUnique x).exists
    exact Subgroup.mul_mem_sup a.property (Subgroup.subset_closure r.property)
  rw [fg_def, ← h]
  exact ((fg_iff_subgroup_fg A).mp ha).sup
    ((Subgroup.fg_iff _).mpr ⟨R, rfl, hR.finite_right⟩)

theorem fg_quotient_finite_iff (N : Subgroup G) [N.Normal] [Finite N] :
    FG (G ⧸ N) ↔ FG G :=
  ⟨fun _ ↦ IsMulFG.of_subgroup_quotient N, fun _ ↦ inferInstance⟩

namespace Generators

variable (P : Generators G ι) (Q : Generators H κ) [Finite κ]

/-- A shortest word in the target lifts with at most linear cost. -/
theorem exists_short_lift (f : G →* H) (hf : Function.Surjective f) :
    ∃ C : ℕ, ∀ y, ∃ x, f x = y ∧ P.wordLength x ≤ C * Q.wordLength y := by
  choose u hu using fun a : κ × Bool ↦ hf (Q.wordProd [a])
  obtain ⟨C, hc⟩ := (Set.finite_range fun a ↦ P.wordLength (u a)).bddAbove
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := Q.exists_isGeodesic y
  rw [hw.eq]
  clear hw
  induction w with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons a w ih =>
    obtain ⟨x, hx, h⟩ := ih
    refine ⟨u a * x, ?_, (P.wordLength_mul_le _ _).trans ?_⟩
    · rw [map_mul, hu, hx, ← wordProd_append]
      rfl
    · rw [List.length_cons, Nat.mul_succ, Nat.add_comm (C * w.length)]
      exact Nat.add_le_add (hc (Set.mem_range_self a)) h

/-- A surjection with finite kernel is a quasi-isometry in any finite word metrics. -/
theorem isQuasiIsometry_of_finite_ker [Finite ι] (f : G →* H) (hf : Function.Surjective f)
    [Finite f.ker] : P.IsQuasiIsometry Q f := by
  obtain ⟨a, ha, h⟩ := P.exists_wordLength_map_le Q f
  obtain ⟨b, hb⟩ := P.exists_short_lift Q f hf
  obtain ⟨r, hr⟩ := (Set.finite_range fun t : f.ker ↦ P.wordLength t.val).bddAbove
  have k (g : G) : P.wordLength g ≤ b * Q.wordLength (f g) + r := by
    obtain ⟨x, hx, hlen⟩ := hb (f g)
    have ht : x⁻¹ * g ∈ f.ker := by simp [MonoidHom.mem_ker, hx]
    have hd : P.wordLength (x⁻¹ * g) ≤ r := hr (Set.mem_range_self (⟨_, ht⟩ : f.ker))
    simpa only [mul_inv_cancel_left] using
      (P.wordLength_mul_le x (x⁻¹ * g)).trans (Nat.add_le_add hlen hd)
  refine P.isQuasiIsometry_of_bounds Q f (C := max a b) (R := r)
    (ha.trans_le (le_max_left _ _)) ?_ ?_
  · intro x y
    rw [← map_inv, ← map_mul]
    exact ⟨Nat.le_add_right_of_le ((h _).trans (Nat.mul_le_mul_right _ (le_max_left _ _))),
      (k _).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _)) le_rfl)⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, by simp⟩

end Generators

namespace QuasiIsometric

theorem of_finiteIndex [FG G] (A : Subgroup G) [A.FiniteIndex] : QuasiIsometric G A := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG A)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)
  have : A.subtype.range.FiniteIndex := by rw [Subgroup.range_subtype]; infer_instance
  exact ((P.quasiIsometric_iff Q).mpr
    ⟨_, P.isQuasiIsometry_of_finiteIndex Q A.subtype Subtype.val_injective⟩).symm

theorem of_finite_quotient [FG G] (N : Subgroup G) [N.Normal] [Finite N] :
    QuasiIsometric G (G ⧸ N) := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG (G ⧸ N))
  have : Finite (QuotientGroup.mk' N).ker := by rw [QuotientGroup.ker_mk']; infer_instance
  exact (P.quasiIsometric_iff Q).mpr
    ⟨_, P.isQuasiIsometry_of_finite_ker Q _ (QuotientGroup.mk'_surjective N)⟩

theorem of_mulEquiv [FG G] (e : G ≃* H) : QuasiIsometric G H := by
  have : FG H := fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG H)
  have : e.toMonoidHom.range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.mpr e.surjective]
    infer_instance
  exact (P.quasiIsometric_iff Q).mpr
    ⟨_, P.isQuasiIsometry_of_finiteIndex Q e.toMonoidHom e.injective⟩

end QuasiIsometric

/-- Finite generation passes across the common quotient. Composing the comparisons
and their quasi-inverses then relates the original groups. -/
theorem WeaklyCommensurable.fg_and_quasiIsometric [FG G] (h : WeaklyCommensurable G H) :
    FG H ∧ QuasiIsometric G H := by
  obtain ⟨A, B, ha, hb, N, M, hn, hm, _, _, ⟨e⟩⟩ := h
  have : FG (B ⧸ M) := fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : FG B := (fg_quotient_finite_iff M).mp inferInstance
  have : FG H := (fg_finiteIndex_iff B).mp inferInstance
  have hG := (QuasiIsometric.of_finiteIndex A).trans (.of_finite_quotient N)
  have hH := (QuasiIsometric.of_finiteIndex B).trans (.of_finite_quotient M)
  exact ⟨inferInstance, (hG.trans (.of_mulEquiv e)).trans hH.symm⟩

end Group
