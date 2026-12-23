/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Foelner
public import Mathlib.GroupTheory.Finiteness

/-!
# Local tests for amenability

**Source.** Löh, *Ergodic Theory of Groups*,
[Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
A Følner test involves finitely many moves, so one can carry it out inside
any amenable subgroup containing those moves.
-/

public section

open Set
open scoped Pointwise

namespace MulAction.HasInvariantProbability

variable {G : Type*} [Group G]

theorem of_local (h : ∀ K : Set G, K.Finite →
    ∃ H : Subgroup G, K ⊆ H ∧ HasInvariantProbability H H) :
    HasInvariantProbability G G := by
  apply FoelnerCondition.amenable
  intro K hk n
  obtain ⟨H, hK, ha⟩ := h K hk
  let L := H.subtype ⁻¹' K
  have hl : L.Finite := hk.preimage H.subtype_injective.injOn
  obtain ⟨s, hs, he⟩ := ha.foelnerCondition L hl n
  have sub : K • (H.subtype '' s) \ (H.subtype '' s) ⊆ H.subtype '' (L • s \ s) := by
    rintro y ⟨hy, hn⟩
    obtain ⟨g, hg, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_smul.mp hy
    let a : H := ⟨g, hK hg⟩
    exact ⟨a * x, ⟨smul_mem_smul (show a ∈ L from hg) hx, fun hu ↦ hn ⟨a * x, hu, rfl⟩⟩, rfl⟩
  refine ⟨_, hs.image H.subtype, ?_⟩
  have hb := ncard_le_ncard sub ((hl.smul hs).sdiff.image _)
  rw [ncard_image_of_injective _ H.subtype_injective] at hb ⊢
  exact (Nat.mul_le_mul_left _ hb).trans_lt he

/-- The finitely generated subgroups detect amenability. -/
theorem iff_fg_subgroups :
    HasInvariantProbability G G ↔
      ∀ H : Subgroup G, H.FG → HasInvariantProbability H H := by
  refine ⟨fun h H _ ↦ h.of_injective H.subtype H.subtype_injective, fun h ↦ of_local ?_⟩
  intro K hk
  exact ⟨Subgroup.closure K, Subgroup.subset_closure, h _ ((Subgroup.fg_iff _).mpr ⟨K, rfl, hk⟩)⟩

theorem of_directed_union {ι : Type*} [Nonempty ι] {H : ι → Subgroup G}
    (hd : Directed (· ≤ ·) H) (hu : ∀ g : G, ∃ i, g ∈ H i)
    (ha : ∀ i, HasInvariantProbability (H i) (H i)) : HasInvariantProbability G G := by
  apply of_local
  intro K hk
  suffices ∃ i, K ⊆ H i by
    obtain ⟨i, hi⟩ := this
    exact ⟨H i, hi, ha i⟩
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, empty_subset _⟩
  | @insert g K _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hu g
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, insert_subset (hjk hj) fun x hx ↦ hik (hi hx)⟩

end MulAction.HasInvariantProbability
