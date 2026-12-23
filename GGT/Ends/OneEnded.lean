/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.InfiniteComponents
public import GGT.Ends.Commensurated

/-!
# One-ended groups and almost invariant subsets

**Source.** Scott and Swarup, *Regular neighbourhoods and canonical decompositions
for groups*, [§2, before Definition 2.3](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25).
We use right translations of labels and the absolute case of their criterion.
-/

@[expose] public section

namespace Group

open SimpleGraph Filter Set

variable {G ι : Type*} [Group G]

/-- One end for some finite generating family. This includes finite generation. -/
def OneEnded (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (P : Generators G (Fin n)), Nat.card (mulCayley (range P.val)).end = 1

namespace Generators

variable (P : Generators G ι) [Finite ι]

theorem oneEnded_iff : OneEnded G ↔ Nat.card (mulCayley (range P.val)).end = 1 := by
  constructor
  · rintro ⟨_, Q, h⟩
    obtain ⟨F, _⟩ := P.changeGenerators_ends Q
    exact (Nat.card_congr F).trans h
  · intro h
    obtain ⟨n, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp P.fg
    obtain ⟨F, _⟩ := Q.changeGenerators_ends P
    exact ⟨n, Q, (Nat.card_congr F).trans h⟩

end Generators

namespace OneEnded

theorem fg (h : OneEnded G) : FG G := by
  obtain ⟨_, P, _⟩ := h
  exact P.fg

theorem infinite (h : OneEnded G) : Infinite G := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨e⟩ := (Nat.card_eq_one_iff_unique.mp h).2
  exact Set.infinite_univ_iff.mp ((end_component_infinite e ∅).mono (subset_univ _))

/-- Any labelling preserved by each right translation off a finite exceptional
set is constant off a single finite set. -/
theorem eventually_constant {X : Type*} (h : OneEnded G) {f : G → X}
    (hf : ∀ g, ∀ᶠ x in cofinite, f (x * g) = f x) :
    ∃ a, ∀ᶠ x in cofinite, f x = a := by
  classical
  obtain ⟨_, P, h⟩ := h
  let := P.mulCayley_locallyFinite
  have he : ∀ᶠ x in cofinite, ∀ i, f (x * P.val i) = f x :=
    eventually_all.mpr fun i ↦ hf _
  let B := eventually_cofinite.mp he
  obtain ⟨C, hC⟩ := P.mulCayley_connected.cofinite_component_of_one_end h B.toFinset
  obtain ⟨x, hx⟩ := C.nonempty
  have good (y : G) (hy : y ∉ (B.toFinset : Set G)) : ∀ i, f (y * P.val i) = f y := by
    rw [B.coe_toFinset] at hy
    exact of_not_not hy
  refine ⟨f x, ?_⟩
  filter_upwards [mem_cofinite.mpr hC] with y hy
  apply ComponentCompl.eq_of_mem f _ hy hx
  intro a b ha hb hab
  obtain ⟨_, _, ⟨i, rfl⟩, rfl | rfl⟩ := (mulCayley_adj' _ _ _).mp hab
  · exact (good _ ha i).symm
  · exact good _ hb i

omit [Group G] in
private theorem finite_or_cofinite_of_eventually_constant {S : Set G} {p : Prop}
    (hp : ∀ᶠ x in cofinite, (x ∈ S) = p) : S.Finite ∨ Sᶜ.Finite := by
  by_cases he : p
  · exact .inr (mem_cofinite.mp (hp.mono fun _ e ↦ e.mpr he))
  · left
    apply (eventually_cofinite.mp hp).subset
    exact fun _ hx e ↦ he (e.mp hx)

/-- Scott and Swarup's absolute criterion. We test membership under right multiplication. -/
theorem finite_or_cofinite (h : OneEnded G) {S : Set G}
    (hs : ∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S) : S.Finite ∨ Sᶜ.Finite := by
  obtain ⟨p, hp⟩ := h.eventually_constant (f := fun x ↦ x ∈ S)
    (fun g ↦ (hs g).mono fun _ h ↦ propext h)
  exact finite_or_cofinite_of_eventually_constant hp

/-- An infinite group with only trivial almost invariant subsets has one end
provided it admits a finite generating family. -/
theorem of_finite_or_cofinite [FG G] [Infinite G]
    (h : ∀ S : Set G, (∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S) →
      S.Finite ∨ Sᶜ.Finite) : OneEnded G := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (show FG G from inferInstance)
  let := P.mulCayley_locallyFinite
  obtain ⟨e⟩ := P.mulCayley_connected.exists_end
  apply P.oneEnded_iff.mpr
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨e⟩⟩
  intro a b
  by_contra hne
  obtain ⟨K, hk⟩ := exists_disjoint_components hne
  have he (g : G) : ∀ᶠ x in cofinite,
      x * g ∈ (a.val (Opposite.op K)).supp ↔ x ∈ (a.val (Opposite.op K)).supp := by
    filter_upwards [P.eventually_component_eq K g] with x hx
    exact Set.ext_iff.mp hx (a.val (Opposite.op K))
  rcases h _ he with hf | hc
  · exact end_component_infinite a K hf
  · exact end_component_infinite b K (hc.subset (Set.disjoint_left.mp hk.symm))

theorem of_eventually_constant [FG G] [Infinite G]
    (h : ∀ f : G → Prop, (∀ g, ∀ᶠ x in cofinite, f (x * g) = f x) →
      ∃ a, ∀ᶠ x in cofinite, f x = a) : OneEnded G := by
  apply of_finite_or_cofinite
  intro S hS
  obtain ⟨p, hp⟩ := h (fun x ↦ x ∈ S) (fun g ↦ (hS g).mono fun _ h ↦ propext h)
  exact finite_or_cofinite_of_eventually_constant hp

/-- One-endedness is preserved by group isomorphisms. -/
theorem of_equiv {H : Type*} [Group H] (h : OneEnded G) (e : G ≃* H) : OneEnded H := by
  have := h.fg
  have := h.infinite
  have : FG H := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have : Infinite H := Infinite.of_injective _ e.injective
  apply of_eventually_constant
  intro f hf
  have hs (g : G) : ∀ᶠ x in cofinite, f (e (x * g)) = f (e x) := by
    simpa only [map_mul] using e.injective.tendsto_cofinite.eventually (hf (e g))
  obtain ⟨p, hp⟩ := h.eventually_constant (f := fun y ↦ f (e y)) hs
  exact ⟨p, by simpa using e.symm.injective.tendsto_cofinite.eventually hp⟩

end OneEnded

theorem oneEnded_iff_finite_or_cofinite [FG G] [Infinite G] :
    OneEnded G ↔ ∀ S : Set G, (∀ g, ∀ᶠ x in cofinite, x * g ∈ S ↔ x ∈ S) →
      S.Finite ∨ Sᶜ.Finite :=
  ⟨fun h _ ↦ h.finite_or_cofinite, OneEnded.of_finite_or_cofinite⟩

end Group
