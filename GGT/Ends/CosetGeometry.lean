/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FiniteDifferences
public import GGT.Ends.QNormalMap

/-!
# The intrinsic word metrics of two matched subgroups

**Sources.** Martínez-Pedroza and Sánchez Saldaña,
[Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8),
compare subgroups for quasi-isometries of pairs. Compare Margolis,
[Lemma 2.7 and Proposition 2.10](https://arxiv.org/pdf/1905.03062#page=8),
for the intrinsic geometry of coarsely embedded subsets.
Here a single matched pair of cosets under a quasi-isometric embedding suffices.
-/

@[expose] public section

open SimpleGraph Set
open scoped Pointwise

theorem Group.QuasiIsometric.oneEnded_iff {G H : Type*} [Group G] [Group H]
    (he : Group.QuasiIsometric G H) : Group.OneEnded G ↔ Group.OneEnded H := by
  obtain ⟨_, _, S, T, g, hg⟩ := he
  obtain ⟨e, _⟩ := S.exists_ends_equiv T hg
  rw [S.oneEnded_iff, T.oneEnded_iff, Nat.card_congr e]

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)
    {A : Subgroup G} {B : Subgroup H} {f : G → H} {x : G} {y : H}

/-- In a finite ambient generating family, bounded steps allow finitely many
subgroup differences, even for a distorted subgroup. -/
theorem controlsDifferences_of_bounds [Finite κ] (x : G) (y : H) {R : A → B → Prop}
    (h : ∀ n : ℕ, ∃ m : ℕ, ∀ ⦃a a' b b'⦄, R a b → R a' b' →
      (mulCayley (range P.val)).dist (x * a.val) (x * a'.val) ≤ n →
      (mulCayley (range Q.val)).dist (y * b.val) (y * b'.val) ≤ m) :
    ControlsDifferences R := by
  intro S hs
  obtain ⟨n, hn⟩ := (hs.image fun a ↦ P.wordLength a.val).bddAbove
  obtain ⟨m, hm⟩ := h n
  refine ⟨_, (Q.finite_wordBall m).preimage
    (show Function.Injective (Subtype.val : B → H) from Subtype.val_injective).injOn, ?_⟩
  intro a a' b b' ha ha' hd
  have he := hm ha ha'
  simp only [P.mulCayley_dist, Q.mulCayley_dist, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left] at he
  exact he (hn ⟨_, hd, rfl⟩)

variable [Finite ι] [Finite κ]
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hm : Q.MatchesCosets f A B x y)

include hf hm

/-- Pull back pairs of nearby points to a correspondence of the two subgroups. -/
theorem exists_coset_correspondence :
    ∃ (R : A → B → Prop) (K : ℕ), (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b) ∧
      ControlsDifferences R ∧ ControlsDifferences (fun b a ↦ R a b) ∧
      ∀ a b, R a b ↔ (mulCayley (range Q.val)).dist (f (x * a.val)) (y * b.val) ≤ K := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hm
  let E := mulCayley (range Q.val)
  let K := max s t
  let R (a : A) (b : B) := E.dist (f (x * a.val)) (y * b.val) ≤ K
  obtain ⟨C, hc⟩ := P.mulCayley_connected.embedding_dist_bounds Q.mulCayley_connected hf
  have d : E.Connected := Q.mulCayley_connected
  refine ⟨R, K, ?_, ?_, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
  · intro a
    obtain ⟨_, ⟨b, hb, rfl⟩, he⟩ := hs _ (mem_image_of_mem f
      (show x * a.val ∈ x • (A : Set G) from ⟨a.val, a.property, rfl⟩))
    exact ⟨⟨b, hb⟩, he.trans (le_max_left _ _)⟩
  · intro b
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, he⟩ := ht (y * b.val) ⟨b.val, b.property, rfl⟩
    exact ⟨⟨a, ha⟩, dist_comm.trans_le (he.trans (le_max_right _ _))⟩
  · apply P.controlsDifferences_of_bounds Q x y
    intro n
    refine ⟨K + (C * n + C + K), fun a a' b b' h h' he ↦ ?_⟩
    have hu := (hc (x * a.val) (x * a'.val)).1.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left C he) C)
    exact d.dist_triangle.trans (Nat.add_le_add (dist_comm.trans_le h)
      (d.dist_triangle.trans (Nat.add_le_add hu h')))
  · apply Q.controlsDifferences_of_bounds P y x
    intro n
    refine ⟨C * (K + (n + K)) + C, fun b b' a a' h h' he ↦ ?_⟩
    apply (hc (x * a.val) (x * a'.val)).2.trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left C
      (d.dist_triangle.trans (Nat.add_le_add h
        (d.dist_triangle.trans (Nat.add_le_add he (dist_comm.trans_le h')))))) C

theorem fg_iff_of_coset_match : FG A ↔ FG B := by
  obtain ⟨R, _, hl, hr, h, k, _⟩ := P.exists_coset_correspondence Q hf hm
  exact ⟨h.fg hl hr, k.fg hr hl⟩

theorem exists_intrinsic_quasiIsometry (ha : FG A) :
    ∃ (n m : ℕ) (S : Generators A (Fin n)) (T : Generators B (Fin m))
      (g : A → B) (K : ℕ), S.IsQuasiIsometry T g ∧
      ∀ a, (mulCayley (range Q.val)).dist (f (x * a.val)) (y * (g a).val) ≤ K := by
  obtain ⟨R, K, hl, hr, h, k, hd⟩ := P.exists_coset_correspondence Q hf hm
  obtain ⟨n, ⟨S⟩⟩ := fg_iff_nonempty_finite_generators.mp ha
  obtain ⟨m, ⟨T⟩⟩ := fg_iff_nonempty_finite_generators.mp (h.fg hl hr ha)
  choose g hg using hl
  exact ⟨n, m, S, T, g, K, h.isQuasiIsometry k hr S T hg, fun a ↦ (hd _ _).mp (hg a)⟩

theorem quasiIsometric_of_coset_match (ha : FG A) : QuasiIsometric A B := by
  obtain ⟨n, m, S, T, g, _, hg, _⟩ := P.exists_intrinsic_quasiIsometry Q hf hm ha
  exact ⟨n, m, S, T, g, hg⟩

theorem oneEnded_iff_of_coset_match : OneEnded A ↔ OneEnded B := by
  exact ⟨fun h ↦ (P.quasiIsometric_of_coset_match Q hf hm h.fg).oneEnded_iff.mp h,
    fun h ↦ (P.quasiIsometric_of_coset_match Q hf hm
      ((P.fg_iff_of_coset_match Q hf hm).mpr h.fg)).oneEnded_iff.mpr h⟩

omit hm in
theorem oneEnded_of_coset_matches
    (hl : ∀ x, ∃ y, Q.MatchesCosets f A B x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f A B x y)
    (ha : OneEnded A) (hna : A.IsQNormal) : OneEnded H := by
  obtain ⟨y, hy⟩ := hl 1
  have hb := (P.oneEnded_iff_of_coset_match Q hf hy).mp ha
  let := Q.fg
  exact hb.of_qNormal ((P.qNormal_iff_of_matches Q hf hl hr).mp hna)

end Group.Generators
