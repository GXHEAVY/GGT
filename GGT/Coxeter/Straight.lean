/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableLength

/-!
# Detecting straight elements by the first failed power

**Sources.** [Marquis, p. 3](https://arxiv.org/pdf/1310.1021#page=3) defines
straight elements and gives a criterion using conjugacy and torsion.
[Parkinson and Yau, Definition 7.1](https://arxiv.org/pdf/2107.09962#page=41)
define super-elementary roots by singleton intersections of inversion sets.
We use reflections for their positive roots. Our argument tracks one such
reflection across all cuts between copies in a first failed power.
-/

@[expose] public section

open Set SimpleGraph
open scoped symmDiff

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element is straight if its powers have the full possible length. -/
def IsStraight (w : W) : Prop := ∀ n : ℕ, cs.length (w ^ n) = n * cs.length w

/-- A reflection corresponding to a super-elementary positive root in
the sense of Parkinson and Yau. -/
def IsSuperElementary (t : W) : Prop :=
  ∃ x y : W, cs.leftInversions x ∩ cs.leftInversions y = {t}

theorem length_pow_le (w : W) (n : ℕ) : cs.length (w ^ n) ≤ n * cs.length w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (cs.length_mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem length_pow_eq_of_le {w : W} {m n : ℕ} (hm : m ≤ n)
    (h : cs.length (w ^ n) = n * cs.length w) :
    cs.length (w ^ m) = m * cs.length w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, Nat.add_mul] at h
  have := cs.length_mul_le (w ^ m) (w ^ k)
  have := cs.length_pow_le w k
  have := cs.length_pow_le w m
  omega

theorem isStraight_iff_stableWordLength_eq (w : W) :
    cs.IsStraight w ↔ cs.generators.stableWordLength w = cs.length w := by
  constructor
  · intro hs
    apply le_antisymm
    · simpa only [cs.generators_wordLength] using cs.generators.stableWordLength_le_length w
    · apply cs.generators.le_stableWordLength
      intro n
      rw [cs.generators_wordLength, hs n, mul_comm]
      simp
  · intro he n
    apply le_antisymm (cs.length_pow_le w n)
    have h := cs.generators.stableWordLength_le_length (w ^ n)
    rw [cs.generators.stableWordLength_pow, he, cs.generators_wordLength] at h
    exact_mod_cast h

theorem length_mul_eq_iff_disjoint (x y : W) :
    cs.length (x * y) = cs.length x + cs.length y ↔
      Disjoint (cs.leftInversions x⁻¹) (cs.leftInversions y) := by
  have c := cs.generators.mulCayley_connected
  have h := cs.isWallMap_leftInversions.mem_vertexInterval_iff
    (x := x⁻¹) (y := 1) (z := y) c
  rw [show cs.simple = cs.generators.val from rfl, c.mem_vertexInterval,
    cs.generators.mulCayley_dist,
    cs.generators.mulCayley_dist, cs.generators.mulCayley_dist] at h
  simpa [cs.generators_wordLength, Set.symmDiff_def, eq_comm] using h

theorem leftInversions_subset_of_length_mul_eq {x y : W}
    (he : cs.length (x * y) = cs.length x + cs.length y) :
    cs.leftInversions x ⊆ cs.leftInversions (x * y) := by
  rw [← cs.mem_vertexInterval_one_iff, show cs.simple = cs.generators.val from rfl,
    cs.generators.mulCayley_connected.mem_vertexInterval,
    cs.generators.mulCayley_dist, cs.generators.mulCayley_dist, cs.generators.mulCayley_dist]
  simp [cs.generators_wordLength, he]

private theorem prefix_singleton {w : W} {A : Set W} (h : ¬Disjoint (cs.leftInversions w) A) :
    ∃ u t : W, cs.leftInversions u ⊆ cs.leftInversions w ∧
      cs.leftInversions u ∩ A = {t} := by
  by_cases hw : w = 1
  · simp [hw] at h
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  let u := w * cs.simple i
  have ha : cs.length (u * cs.simple i) = cs.length u + cs.length (cs.simple i) := by
    rw [cs.length_simple]
    simpa [u] using (cs.isRightDescent_iff.mp hi).symm
  have hs : cs.leftInversions u ⊆ cs.leftInversions w := by
    simpa [u] using cs.leftInversions_subset_of_length_mul_eq ha
  by_cases hd : Disjoint (cs.leftInversions u) A
  · have hc : (cs.leftInversions w \ cs.leftInversions u).ncard = 1 := by
      have e := ncard_sdiff_add_ncard_of_subset hs (cs.finite_leftInversions w)
      rw [cs.ncard_leftInversions, cs.ncard_leftInversions] at e
      have hu : cs.length u + 1 = cs.length w := cs.isRightDescent_iff.mp hi
      omega
    obtain ⟨t, ht⟩ := ncard_eq_one.mp hc
    have sub : cs.leftInversions w ∩ A ⊆ {t} := by
      rw [← ht]
      exact fun _ hx ↦ ⟨hx.1, fun hx' ↦ Set.disjoint_left.mp hd hx' hx.2⟩
    obtain ⟨r, hr, ha⟩ := Set.not_disjoint_iff.mp h
    refine ⟨w, t, Subset.rfl, sub.antisymm (singleton_subset_iff.mpr ?_)⟩
    exact (mem_singleton_iff.mp (sub ⟨hr, ha⟩)) ▸ (show r ∈ cs.leftInversions w ∩ A from ⟨hr, ha⟩)
  · obtain ⟨v, t, hv, ht⟩ := prefix_singleton hd
    exact ⟨v, t, hv.trans hs, ht⟩
termination_by cs.length w
decreasing_by exact hi

private theorem disjoint_conj_of_additive {x y : W}
    (he : cs.length (x * y) = cs.length x + cs.length y) :
    Disjoint (cs.leftInversions x) (MulAut.conj x '' cs.leftInversions y) := by
  have hs := cs.leftInversions_subset_of_length_mul_eq he
  rw [cs.leftInversions_mul] at hs
  refine Set.disjoint_left.mpr fun t ht ha ↦ ?_
  have := mem_symmDiff.mp (hs ht)
  tauto

private theorem additive_pow_split {w : W} {q i j : ℕ}
    (h : cs.length (w ^ q) = q * cs.length w) (hij : i + j ≤ q) :
    cs.length (w ^ i * w ^ j) = cs.length (w ^ i) + cs.length (w ^ j) := by
  rw [← pow_add, cs.length_pow_eq_of_le hij h, cs.length_pow_eq_of_le (by omega : i ≤ q) h,
    cs.length_pow_eq_of_le (by omega : j ≤ q) h, Nat.add_mul]

private theorem inv_pow_mono {w : W} {q i j : ℕ}
    (h : cs.length (w ^ q) = q * cs.length w) (hi : i ≤ j) (hj : j ≤ q) :
    cs.leftInversions (w ^ i) ⊆ cs.leftInversions (w ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add]
  exact cs.leftInversions_subset_of_length_mul_eq (cs.additive_pow_split h hj)

omit [Group W] in
private theorem inter_eq_of_symmDiff {A X Y : Set W}
    (hX : Disjoint A X) (hY : Disjoint A (A ∆ Y)) :
    (A ∆ X) ∩ (A ∆ Y) = X ∩ Y := by
  ext t
  have hx : t ∈ A → t ∉ X := fun ha ↦ Set.disjoint_left.mp hX ha
  have hy : t ∈ A → t ∉ A ∆ Y := fun ha ↦ Set.disjoint_left.mp hY ha
  simp only [mem_inter_iff, mem_symmDiff] at hy ⊢
  tauto

private theorem witness_at_cut {w u t : W} {q j : ℕ} (hj : j < q)
    (h : cs.length (w ^ q) = q * cs.length w)
    (hu : cs.leftInversions u ⊆ cs.leftInversions w)
    (ht : cs.leftInversions u ∩ cs.leftInversions (w ^ q)⁻¹ = {t}) :
    let z := MulAut.conj (w ^ j) t
    cs.IsSuperElementary z ∧ z ∈ cs.leftInversions (w ^ (j + 1)) ∧
      z ∉ cs.leftInversions (w ^ j) ∧ z ∈ cs.leftInversions (w ^ (q - j))⁻¹ := by
  let y := MulAut.conj (w ^ j)
  have hd : Disjoint (cs.leftInversions (w ^ j)) (y '' cs.leftInversions w) := by
    apply cs.disjoint_conj_of_additive
    simpa only [pow_one] using cs.additive_pow_split h (show j + 1 ≤ q from hj)
  have hb : Disjoint (cs.leftInversions (w ^ j)) (cs.leftInversions (w ^ (q - j))⁻¹) :=
    ((cs.length_mul_eq_iff_disjoint _ _).mp
      (cs.additive_pow_split h (by omega : q - j + j ≤ q))).symm
  have hy : w ^ j * (w ^ q)⁻¹ = (w ^ (q - j))⁻¹ := by
    have he : w ^ q = w ^ (q - j) * w ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
    rw [he, mul_inv_rev, mul_inv_cancel_left]
  have hx : cs.leftInversions (w ^ j * u) ∩ cs.leftInversions (w ^ (q - j))⁻¹ = {y t} := by
    rw [← hy, cs.leftInversions_mul] at hb
    rw [← hy, cs.leftInversions_mul, cs.leftInversions_mul,
      inter_eq_of_symmDiff (hd.mono_right (image_mono hu)) hb, ← image_inter y.injective,
      ht, image_singleton]
  have hm : y t ∈ y '' cs.leftInversions w :=
    mem_image_of_mem y (hu ((show t ∈ cs.leftInversions u ∩ cs.leftInversions (w ^ q)⁻¹ by
      rw [ht]; exact mem_singleton _).1))
  have hn : y t ∉ cs.leftInversions (w ^ j) := fun e ↦ Set.disjoint_left.mp hd e hm
  refine ⟨⟨_, _, hx⟩, ?_, hn, ?_⟩
  · rw [pow_succ, cs.leftInversions_mul]
    exact mem_symmDiff.mpr (.inr ⟨hm, hn⟩)
  · exact (show y t ∈ cs.leftInversions (w ^ j * u) ∩ cs.leftInversions (w ^ (q - j))⁻¹ by
      rw [hx]; exact mem_singleton _).2

/-- Suppose the first shortening is at exponent q + 1. A single reflection
from N(w) has q distinct consecutive conjugates, all super-elementary.
The last one belongs to N(w⁻¹). -/
theorem first_failure_chain {w : W} {q : ℕ} (h : cs.length (w ^ q) = q * cs.length w)
    (hfail : cs.length (w ^ (q + 1)) ≠ (q + 1) * cs.length w) :
    ∃ t ∈ cs.leftInversions w,
      Function.Injective (fun j : Fin q ↦ MulAut.conj (w ^ (j : ℕ)) t) ∧
      (∀ j < q, cs.IsSuperElementary (MulAut.conj (w ^ j) t) ∧
        MulAut.conj (w ^ j) t ∈ cs.leftInversions (w ^ q)) ∧
      MulAut.conj (w ^ (q - 1)) t ∈ cs.leftInversions w⁻¹ := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hfail)
  rw [pow_succ, Nat.succ_mul, ← h, Ne, cs.length_mul_eq_iff_disjoint] at hfail
  obtain ⟨u, t, hu, ht⟩ := cs.prefix_singleton
    (show ¬Disjoint (cs.leftInversions w) (cs.leftInversions (w ^ q)⁻¹)
      from fun he ↦ hfail he.symm)
  have hu' : t ∈ cs.leftInversions u ∩ cs.leftInversions (w ^ q)⁻¹ := by simp [ht]
  have cut := fun j hj ↦ cs.witness_at_cut (j := j) hj h hu ht
  refine ⟨t, hu hu'.1, ?_, fun j hj ↦ ⟨(cut j hj).1,
    cs.inv_pow_mono h (show j + 1 ≤ q from hj) le_rfl (cut j hj).2.1⟩, ?_⟩
  · have sep (i j : Fin q) (hij : i < j) :
        MulAut.conj (w ^ (i : ℕ)) t ≠ MulAut.conj (w ^ (j : ℕ)) t := by
      have hi := cs.inv_pow_mono h (show (i : ℕ) + 1 ≤ (j : ℕ) from hij) j.isLt.le
      have hm := hi (cut i i.isLt).2.1
      exact fun he ↦ (cut j j.isLt).2.2.1 (he ▸ hm)
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h ↦ sep _ _ h he.symm))
      (le_of_not_gt (fun h ↦ sep _ _ h he))
  · have hx := (cut (q - 1) (by omega)).2.2.2
    rwa [show q - (q - 1) = 1 by omega, pow_one] at hx

theorem exists_first_failure {w : W} (h : ¬cs.IsStraight w) :
    ∃ q : ℕ, cs.length (w ^ q) = q * cs.length w ∧
      cs.length (w ^ (q + 1)) ≠ (q + 1) * cs.length w := by
  classical
  have hn := not_forall.mp h
  have hx := Nat.find_spec hn
  have hp : 0 < Nat.find hn := Nat.pos_of_ne_zero (by intro he; simp [he] at hx)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨q, by_contra fun he ↦ ?_, by rw [hq] at hx; exact hx⟩
  have := Nat.find_min' hn he
  omega

/-- No bound on all super-elementary reflections is needed. It suffices
to block long chains starting in the inversion set of the element. -/
theorem isStraight_of_chain_bound {w : W} {m : ℕ}
    (he : cs.length (w ^ m) = m * cs.length w)
    (hb : ∀ t ∈ cs.leftInversions w, ∃ j < m, ¬cs.IsSuperElementary (MulAut.conj (w ^ j) t)) :
    cs.IsStraight w := by
  by_contra hs
  obtain ⟨q, hq, hf⟩ := cs.exists_first_failure hs
  have hmq : m ≤ q := le_of_not_gt fun h ↦ hf (cs.length_pow_eq_of_le h he)
  obtain ⟨t, ht, _, hh, _⟩ := cs.first_failure_chain hq hf
  obtain ⟨j, hj, hn⟩ := hb t ht
  exact hn (hh j (hj.trans_le hmq)).1

/-- If each relevant forward orbit contains at most K super-elementary
reflections, the single exponent K + 1 suffices. The covering sets
may differ by orbit and may overestimate the relevant reflections. -/
theorem isStraight_iff_of_orbit_bound (w : W) (K : ℕ)
    (hb : ∀ t ∈ cs.leftInversions w, ∃ E : Set W, E.Finite ∧ E.ncard ≤ K ∧
      ∀ j : ℕ, cs.IsSuperElementary (MulAut.conj (w ^ j) t) → MulAut.conj (w ^ j) t ∈ E) :
    cs.IsStraight w ↔ cs.length (w ^ (K + 1)) = (K + 1) * cs.length w := by
  refine ⟨fun h ↦ h _, fun he ↦ ?_⟩
  by_contra hs
  obtain ⟨q, hq, hf⟩ := cs.exists_first_failure hs
  obtain ⟨t, ht, hi, hh, _⟩ := cs.first_failure_chain hq hf
  obtain ⟨E, hE, hn, hu⟩ := hb t ht
  have sub : range (fun j : Fin q ↦ MulAut.conj (w ^ (j : ℕ)) t) ⊆ E := by
    rintro _ ⟨j, rfl⟩
    exact hu j (hh _ j.isLt).1
  have hc := (ncard_le_ncard sub hE).trans hn
  rw [ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact hf (cs.length_pow_eq_of_le (Nat.succ_le_succ hc) he)

/-- Any finite cover of the super-elementary reflections gives a uniform
power test. Finiteness of the cover is an explicit hypothesis. -/
theorem isStraight_iff_of_cover (w : W) {E : Set W} (hf : E.Finite)
    (h : ∀ t, cs.IsSuperElementary t → t ∈ E) :
    cs.IsStraight w ↔ cs.length (w ^ (E.ncard + 1)) = (E.ncard + 1) * cs.length w :=
  cs.isStraight_iff_of_orbit_bound w E.ncard
    (fun _ _ ↦ ⟨E, hf, le_rfl, fun _ ↦ h _⟩)


end CoxeterSystem
