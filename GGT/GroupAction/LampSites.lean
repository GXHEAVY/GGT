/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import Mathlib.Data.Set.Card

/-!
# Lamps on a finite set of sites

**Source.** [*Amenability 2*, preamble to Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1).
The kernel of the position map is the union of the groups of configurations
on finite sets of sites. Each is a finite direct product of lamp groups.
-/

@[expose] public section

namespace RestrictedWreath

open Set Function

variable {D Q : Type*} [Group D] [Group Q]

open scoped Classical in
/-- Extend a configuration by the identity away from the selected sites. -/
noncomputable def sites (D : Type*) [Group D] {s : Set Q} (hs : s.Finite) :
    (s → D) →* RestrictedWreath D Q where
  toFun f := ⟨⟨fun q ↦ if h : q ∈ s then f ⟨q, h⟩ else 1, 1⟩, by
    apply hs.subset
    intro q
    change (if h : q ∈ s then f ⟨q, h⟩ else 1) ≠ 1 → q ∈ s
    split <;> simp_all⟩
  map_one' := by
    apply Subtype.ext
    ext <;> simp
  map_mul' f g := by
    apply Subtype.ext
    ext i
    · simp; split <;> simp
    · simp

variable {s : Set Q} (hs : s.Finite)

@[simp] theorem sites_left (f : s → D) (i : s) : (sites D hs f).val.left i = f i := by
  classical
  simp [sites]

@[simp] theorem sites_right (f : s → D) : (sites D hs f).val.right = 1 := rfl

theorem sites_injective : Injective (sites D hs) := by
  intro f g h
  funext i
  simpa using congrArg (fun x : RestrictedWreath D Q ↦ x.val.left i) h

theorem mem_sites_iff (x : RestrictedWreath D Q) :
    x ∈ (sites D hs).range ↔ position D Q x = 1 ∧ mulSupport x.val.left ⊆ s := by
  classical
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨rfl, fun i hi ↦ ?_⟩
    by_contra hn
    simp [mem_mulSupport, sites, hn] at hi
  · rintro ⟨hp, hx⟩
    refine ⟨fun i ↦ x.val.left i, Subtype.ext ?_⟩
    ext i
    · by_cases hi : i ∈ s
      · simp [sites, hi]
      have he : x.val.left i = 1 := of_not_not fun h ↦ hi (hx h)
      simp [sites, hi, he]
    · exact hp.symm

theorem card_sites (D : Type*) [Group D] :
    Nat.card (sites D hs).range = Nat.card D ^ s.ncard := by
  have := hs.to_subtype
  rw [← Nat.card_congr (MonoidHom.ofInjective (sites_injective hs (D := D))).toEquiv,
    Nat.card_fun, Nat.card_coe_set_eq]

/-- Each finite collection in the kernel can be supported on one finite set. -/
theorem exists_sites_of_finite {K : Set (position D Q).ker} (hk : K.Finite) :
    ∃ (s : Set Q) (hs : s.Finite), ∀ x ∈ K, x.val ∈ (sites D hs).range := by
  let t := fun x : (position D Q).ker ↦ mulSupport x.val.val.left
  have ht : (⋃ x ∈ K, t x).Finite := hk.biUnion fun x _ ↦ x.val.property
  refine ⟨_, ht, fun x hx ↦ (mem_sites_iff ht _).mpr ⟨x.property, ?_⟩⟩
  exact subset_iUnion₂_of_subset x hx Subset.rfl

theorem exists_subgroup_card_pow (D Q : Type*) [Group D] [Group Q] [Finite D] [Infinite Q]
    (n : ℕ) : ∃ H : Subgroup (RestrictedWreath D Q), Finite H ∧ Nat.card H = Nat.card D ^ n := by
  obtain ⟨s, _, hs, hn⟩ := (infinite_univ : (univ : Set Q).Infinite).exists_subset_ncard_eq n
  have := hs.to_subtype
  refine ⟨(sites D hs).range, ?_, by rw [card_sites, hn]⟩
  exact Finite.of_surjective _ (sites D hs).rangeRestrict_surjective

end RestrictedWreath
