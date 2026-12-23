/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Diagonal
public import GGT.Ends.Translate
public import GGT.Ends.Cayley

/-!
# Hopf's theorem on the possible numbers of ends

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§21.A, after Prop. 21.5](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246).
For connected locally finite quasi-transitive graphs we prove the absence of
isolated ends in the presence of three ends, and deduce uncountability.
-/

public section

open Opposite Set

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- A single finite cut suffices to distinguish any three distinct ends. -/
theorem exists_three_components {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ S : Finset V, S.Nonempty ∧ a.val (op S) ≠ b.val (op S) ∧
      a.val (op S) ≠ d.val (op S) ∧ b.val (op S) ≠ d.val (op S) := by
  classical
  have sep {e f : D.end} (hne : e ≠ f) :
      ∃ K : Finset V, ∀ L : Finset V, K ⊆ L → e.val (op L) ≠ f.val (op L) := by
    obtain ⟨K, hk⟩ := exists_disjoint_components hne
    obtain ⟨x, hx⟩ := (e.val (op K)).nonempty
    refine ⟨K, fun L h he ↦ Set.disjoint_left.mp hk hx ?_⟩
    rw [← end_eq_of_subset h he]
    exact hx
  obtain ⟨x, _⟩ := (a.val (op ∅)).nonempty
  obtain ⟨K, hk⟩ := sep hab
  obtain ⟨L, hl⟩ := sep had
  obtain ⟨M, hm⟩ := sep hbd
  refine ⟨insert x (K ∪ L ∪ M), Finset.insert_nonempty .., hk _ ?_, hl _ ?_, hm _ ?_⟩ <;>
    intro y hy <;> simp [hy]

namespace InvariantUnder

variable {G : Type*} [Group G] [MulAction G V] (ha : D.InvariantUnder G)
  (c : D.Connected) [D.LocallyFinite]

include ha c

/-- At corresponding cuts an automorphism transports end components injectively. -/
theorem exists_translate_ends (g : G) {S L : Finset V} (he : ∀ x, g • x ∈ L ↔ x ∈ S) :
    ∃ f : D.end → D.end, ∀ a b : D.end, (f a).val (op L) = (f b).val (op L) →
      a.val (op S) = b.val (op S) := by
  have hex (a : D.end) : ∃ d : D.end,
      ∀ x, g • x ∈ (d.val (op L)).supp ↔ x ∈ (a.val (op S)).supp := by
    obtain ⟨U, hu⟩ := ha.exists_smul_component g (L := (L : Set V)) he (a.val (op S))
    have hi : U.supp.Infinite := by
      apply ((end_component_infinite a S).image (MulAction.toPerm g).injective.injOn).mono
      rintro _ ⟨x, hx, rfl⟩
      exact (hu x).mpr hx
    obtain ⟨d, hd⟩ := c.exists_end_of_infinite_component hi
    exact ⟨d, by rw [hd]; exact hu⟩
  choose f hf using hex
  refine ⟨f, fun a b hab ↦ ?_⟩
  obtain ⟨x, hx⟩ := (a.val (op S)).nonempty
  have h := (hf a x).mpr hx
  rw [hab] at h
  exact hx.choose_spec.symm.trans ((hf b x).mp h).choose_spec

variable [Finite (MulAction.orbitRel.Quotient G V)]

/-- With three ends, every end shares each of its components with a different end. -/
theorem no_isolated_end {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (e : D.end) (K : Finset V) : ∃ u : D.end, u ≠ e ∧ u.val (op K) = e.val (op K) := by
  obtain ⟨S, ⟨s, hs⟩, h₁, h₂, h₃⟩ := exists_three_components hab had hbd
  obtain ⟨g, L, B, he, hl, hk⟩ := ha.exists_deep_translate c (end_component_infinite e K) S
  obtain ⟨f, hf⟩ := ha.exists_translate_ends c g he
  obtain ⟨u, hu, hu'⟩ :
      ∃ u : D.end, u.val (op L) ≠ B ∧ u.val (op L) ≠ e.val (op L) := by
    by_contra! h
    have aux (x : D.end) : (f x).val (op L) = B ∨ (f x).val (op L) = e.val (op L) :=
      or_iff_not_imp_left.mpr (h (f x))
    have h₄ := mt (hf a b) h₁
    have h₅ := mt (hf a d) h₂
    have h₆ := mt (hf b d) h₃
    grind [aux a, aux b, aux d]
  have hsub := ComponentCompl.subset_of_cut_subset c ⟨g • s, (he _).mpr hs⟩ hl
    ((ComponentCompl.pairwise_disjoint hu).mono_right hk)
  obtain ⟨x, hx, hx'⟩ := end_common_vertex u K L
  exact ⟨u, fun h ↦ hu' (by rw [h]), hx.choose_spec.symm.trans (hsub hx').choose_spec⟩

/-- Three ends force uncountably many. -/
theorem uncountable_end {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Uncountable D.end := by
  have : Nonempty D.end := ⟨a⟩
  exact c.uncountable_end_of_no_isolated (ha.no_isolated_end c hab had hbd)

/-- Hopf's trichotomy for infinite quasi-transitive graphs. -/
theorem ends_trichotomy [Infinite V] :
    Nat.card D.end = 1 ∨ Nat.card D.end = 2 ∨ Uncountable D.end := by
  obtain ⟨a⟩ := c.exists_end
  by_cases h : ∀ b : D.end, b = a
  · exact .inl (Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y ↦ (h x).trans (h y).symm⟩, ⟨a⟩⟩)
  push Not at h
  obtain ⟨b, hb⟩ := h
  by_cases h : ∀ d : D.end, d = a ∨ d = b
  · exact .inr (.inl (Nat.card_eq_two_iff.mpr ⟨a, b, hb.symm, Set.eq_univ_of_forall h⟩))
  push Not at h
  obtain ⟨d, hd, hd'⟩ := h
  exact .inr (.inr (ha.uncountable_end c hb hd'.symm hd.symm))

end InvariantUnder

end SimpleGraph

open SimpleGraph

/-- Hopf's trichotomy for infinite groups with a finite generating family. -/
theorem Group.Generators.ends_trichotomy {G ι : Type*} [Group G] [Infinite G]
    (P : Group.Generators G ι) [Finite ι] :
    Nat.card (mulCayley (range P.val)).end = 1 ∨ Nat.card (mulCayley (range P.val)).end = 2 ∨
      Uncountable (mulCayley (range P.val)).end := by
  let := P.mulCayley_locallyFinite
  have ha : (mulCayley (range P.val)).InvariantUnder G :=
    fun _ _ _ ↦ mulCayley_adj_mul_iff_right
  have := (MulAction.pretransitive_iff_subsingleton_quotient G G).mp inferInstance
  exact ha.ends_trichotomy P.mulCayley_connected

/-- For a group known to have multiple ends, only two possibilities remain. -/
theorem Group.Generators.two_or_uncountable_ends {G ι : Type*} [Group G]
    (P : Group.Generators G ι) [Finite ι] (h : Nontrivial (mulCayley (range P.val)).end) :
    Nat.card (mulCayley (range P.val)).end = 2 ∨ Uncountable (mulCayley (range P.val)).end := by
  obtain ⟨a, b, hne⟩ := h
  have : Infinite G :=
    Set.infinite_univ_iff.mp ((end_component_infinite a ∅).mono (subset_univ _))
  exact P.ends_trichotomy.resolve_left fun he ↦
    hne ((Nat.card_eq_one_iff_unique.mp he).1.allEq _ _)

/-- Once multiple ends are known, excluding two ends suffices for uncountability. -/
theorem Group.Generators.uncountable_ends_iff_of_nontrivial {G ι : Type*} [Group G]
    (P : Group.Generators G ι) [Finite ι] (h : Nontrivial (mulCayley (range P.val)).end) :
    Uncountable (mulCayley (range P.val)).end ↔ Nat.card (mulCayley (range P.val)).end ≠ 2 := by
  refine ⟨fun hu ↦ ?_, fun hn ↦ (P.two_or_uncountable_ends h).resolve_left hn⟩
  rw [Nat.card_eq_zero_of_infinite]
  decide
