/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.OneEnded

/-!
# Generating a one-ended group from intersecting subgroups

**Source.** Koberda, *Geometry and Combinatorics via Right-Angled Artin Groups*,
[sketch of Theorem 15.3.2, pp. 488–489](https://par.nsf.gov/servlets/purl/10421578#page=15).
We isolate the case of two one-ended groups with infinite intersection.
The label argument only needs generation by the subgroups.
-/

@[expose] public section

open Filter Set Subgroup

variable {G X : Type*} [Group G] {A B : Subgroup G} {f : G → X}

/-- Group elements whose right translations preserve every value of a function. -/
def Function.rightPeriods (c : G → X) : Subgroup G where
  carrier := {g | ∀ x, c (x * g) = c x}
  one_mem' := fun x ↦ by rw [mul_one]
  mul_mem' := fun {a b} h k x ↦ by rw [← mul_assoc, k, h]
  inv_mem' := fun {a} h x ↦ by simpa using (h (x * a⁻¹)).symm

/-- Finitely many exceptions per coset suffice when most cosets are constant. -/
theorem Subgroup.FG.eventually_constant_of_cosets [Infinite A] (h : A.FG)
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x)
    {a : X} (hc : ∀ x : G, ∀ᶠ k : A in cofinite, f (x * k.val) = a) :
    ∀ᶠ x in cofinite, f x = a := by
  obtain ⟨S, hS, good⟩ := h.exists_finite_exceptional_cosets hf
  let E (q : G ⧸ A) := (fun k : A ↦ q.out * k.val) '' {k : A | ¬ f (q.out * k.val) = a}
  have he : (⋃ q ∈ S, E q).Finite :=
    hS.biUnion fun q _ ↦ (eventually_cofinite.mp (hc q.out)).image _
  apply eventually_cofinite.mpr
  apply he.subset
  intro x hx
  by_cases hs : (x : G ⧸ A) ∈ S
  · let q : G ⧸ A := x
    have hn : q.out⁻¹ * x ∈ A := QuotientGroup.eq.mp (Quotient.out_eq q)
    refine mem_iUnion₂.mpr ⟨q, hs, ⟨q.out⁻¹ * x, hn⟩, ?_, mul_inv_cancel_left _ _⟩
    change ¬ f (q.out * (q.out⁻¹ * x)) = a
    rwa [mul_inv_cancel_left]
  · obtain ⟨k, hk⟩ := (hc x).exists
    exact (hx ((good x hs _ k.property).symm.trans hk)).elim

namespace Group.OneEnded

/-- On each left coset of a one-ended subgroup, the labels have an eventual value. -/
theorem coset_value (h : OneEnded A) (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x)
    (x : G) : ∃ a, ∀ᶠ k : A in cofinite, f (x * k.val) = a := by
  apply h.eventually_constant (f := fun k : A ↦ f (x * k.val))
  intro g
  have hi : Function.Injective (fun k : A ↦ x * k.val) :=
    (mul_right_injective x).comp Subtype.val_injective
  simpa only [Subgroup.coe_mul, mul_assoc] using hi.tendsto_cofinite.eventually (hf g.val)

/-- A value assigned to a left coset is independent of its representative. -/
theorem coset_value_mul [Infinite A] {c : G → X}
    (hc : ∀ x : G, ∀ᶠ k : A in cofinite, f (x * k.val) = c x)
    (x : G) {g : G} (hg : g ∈ A) : c (x * g) = c x := by
  obtain ⟨k, hk, hk'⟩ := ((hc (x * g)).and
    ((mul_right_injective (⟨g, hg⟩ : A)).tendsto_cofinite.eventually (hc x))).exists
  rw [← hk, mul_assoc]
  exact hk'

/-- Infinite overlap forces the eventual values on two cosets to agree. -/
theorem coset_value_eq [Infinite ↥(A ⊓ B)] {x : G} {a b : X}
    (ha : ∀ᶠ k : A in cofinite, f (x * k.val) = a)
    (hb : ∀ᶠ k : B in cofinite, f (x * k.val) = b) : a = b := by
  have ia := (Subgroup.inclusion_injective (show A ⊓ B ≤ A from inf_le_left))
  have ib := (Subgroup.inclusion_injective (show A ⊓ B ≤ B from inf_le_right))
  obtain ⟨k, hk, hl⟩ :=
    ((ia.tendsto_cofinite.eventually ha).and (ib.tendsto_cofinite.eventually hb)).exists
  exact hk.symm.trans hl

/-- If the two subgroups generate, there is a single eventual value in the whole group. -/
theorem eventually_constant_of_sup (ha : OneEnded A) (hb : OneEnded B)
    [Infinite ↥(A ⊓ B)] (hs : A ⊔ B = ⊤)
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x) :
    ∃ a, ∀ᶠ x in cofinite, f x = a := by
  have := ha.infinite
  have := hb.infinite
  choose c hc using ha.coset_value hf
  have hd (x : G) : ∀ᶠ k : B in cofinite, f (x * k.val) = c x := by
    obtain ⟨b, h⟩ := hb.coset_value hf x
    rwa [coset_value_eq (hc x) h]
  have le : A ⊔ B ≤ Function.rightPeriods c :=
    sup_le (fun _ hg x ↦ coset_value_mul hc x hg) (fun _ hg x ↦ coset_value_mul hd x hg)
  rw [hs] at le
  refine ⟨c 1, Subgroup.FG.eventually_constant_of_cosets (A := A) ha.fg hf ?_⟩
  intro x
  have hx : c (1 * x) = c 1 := le (mem_top x) 1
  rw [one_mul] at hx
  rw [← hx]
  exact hc x

/-- The ambient group need not have a specified presentation or generating family. -/
theorem of_sup (ha : OneEnded A) (hb : OneEnded B) [Infinite ↥(A ⊓ B)]
    (hs : A ⊔ B = ⊤) : OneEnded G := by
  have := ha.infinite
  have : Infinite G := Infinite.of_injective _ A.subtype_injective
  have : FG G := by
    rw [Group.fg_def, ← hs]
    exact Subgroup.FG.sup ha.fg hb.fg
  exact of_eventually_constant fun _ ↦ ha.eventually_constant_of_sup hb hs

end Group.OneEnded
