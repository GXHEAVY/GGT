/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallParity
public import GGT.Coxeter.WordLength
public import GGT.Presentation.Rotations
import Mathlib.Data.List.GetD

/-!
# One more letter in a cyclic geodesic Coxeter word

**Source.** Dyer, [equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
describes inversions under multiplication. We use the ordered crossings of a
word to test a periodic block one letter longer than the period.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If both end deletions are reduced, only the two end crossings can coincide. -/
theorem isReduced_sandwich_iff {i j : B} {u : List B} (hl : cs.IsReduced (i :: u))
    (hr : cs.IsReduced (u ++ [j])) :
    cs.IsReduced ((i :: u) ++ [j]) ↔
      MulAut.conj (cs.wordProd (i :: u)) (cs.simple j) ≠ cs.simple i := by
  have ht : (cs.leftInvSeq ((i :: u) ++ [j])).tail.Nodup := by
    simp only [List.cons_append, leftInvSeq, List.tail_cons]
    exact hr.nodup_leftInvSeq.map (MulAut.conj _).injective
  have hs := hl.nodup_leftInvSeq
  rw [leftInvSeq, List.nodup_cons] at hs
  rw [cs.isReduced_iff_nodup_leftInvSeq]
  rw [← List.concat_eq_append, cs.leftInvSeq_concat, List.concat_eq_append,
    leftInvSeq, List.cons_append] at ht ⊢
  rw [List.tail_cons] at ht
  rw [List.nodup_cons, and_iff_left ht, List.mem_append, List.mem_singleton, not_or,
    and_iff_right hs.1]
  exact ne_comm

variable {w : List (B × Bool)} {i : ℕ}

local notation "P" => cs.generators

private theorem rotation_isGeodesic (h : (P).HasLocalPowers w.length w)
    (hi : i ≤ w.length) : (P).IsGeodesic (w.rotate i) := by
  by_cases he : w.length = 0
  · rw [List.length_eq_zero_iff.mp he]
    simp [Group.Generators.IsGeodesic]
  rcases hi.eq_or_lt with rfl | hl
  · simpa using ((P).hasLocalPowers_length_iff w).mp h 0 (by omega)
  · exact ((P).hasLocalPowers_length_iff w).mp h i hl

theorem mem_geodesicOffsets_iff_rotated (h : (P).HasLocalPowers w.length w) (hi : i < w.length) :
    i ∈ (P).geodesicOffsets (w.length + 1) w ↔
      MulAut.conj ((P).wordProd (w.rotate i)) (cs.simple w[i].1) ≠ cs.simple w[i].1 := by
  have hl := cs.rotation_isGeodesic h hi.le
  have hr := cs.rotation_isGeodesic h (i := i + 1) hi
  rw [← List.rotate_rotate] at hr
  rw [(P).mem_geodesicOffsets_succ_length w hi, cs.generators_isGeodesic_iff,
    cs.generators_wordProd]
  have ht := List.head?_rotate hi
  rw [List.getElem?_eq_getElem hi] at ht
  cases he : w.rotate i with
  | nil => simp [he] at ht
  | cons a u =>
    rw [he] at ht hl hr
    have ha : a = w[i] := Option.some.inj ht
    subst a
    rw [List.rotate_cons_succ, List.rotate_zero, cs.generators_isGeodesic_iff,
      List.map_append, List.map_singleton] at hr
    rw [cs.generators_isGeodesic_iff, List.map_cons] at hl
    rw [List.map_append, List.map_cons, List.map_singleton]
    exact cs.isReduced_sandwich_iff hl hr

/-- A successful offset is exactly a wall moved by the product of the period. -/
theorem mem_geodesicOffsets_iff_moved (h : (P).HasLocalPowers w.length w)
    (hi : i < w.length) :
    i ∈ (P).geodesicOffsets (w.length + 1) w ↔
      let t := (cs.leftInvSeq (w.map Prod.fst)).getD i 1
      MulAut.conj ((P).wordProd w) t ≠ t := by
  rw [cs.mem_geodesicOffsets_iff_rotated h hi, cs.getD_leftInvSeq, ← List.map_take,
    ← cs.generators_wordProd, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some]
  rw [← (MulAut.conj ((P).wordProd (w.take i))).injective.ne_iff,
    ← MulAut.mul_apply, ← map_mul, (P).wordProd_rotate w hi.le, ← mul_assoc,
    mul_inv_cancel_left, map_mul, MulAut.mul_apply]
  rfl

/-- The number of one-letter extensions depends only on the element represented
by the cyclic geodesic, even for words unrelated by cyclic rotation. -/
theorem card_geodesicOffsets_eq_moved (h : (P).HasLocalPowers w.length w) :
    ((P).geodesicOffsets (w.length + 1) w).card =
      {t ∈ cs.leftInversions ((P).wordProd w) | MulAut.conj ((P).wordProd w) t ≠ t}.ncard := by
  have hg : (P).IsGeodesic w := by simpa using cs.rotation_isGeodesic h (Nat.zero_le _)
  have hr := (cs.generators_isGeodesic_iff w).mp hg
  let l := cs.leftInvSeq (w.map Prod.fst)
  let s := (P).geodesicOffsets (w.length + 1) w
  have hl : l.length = w.length := by simp [l]
  have hlt {i : ℕ} (hi : i ∈ s) : i < l.length :=
    hl.symm ▸ ((P).mem_geodesicOffsets.mp hi).1
  have hinj : Set.InjOn (fun i ↦ l.getD i 1) (↑s : Set ℕ) := by
    intro i hi j hj he
    dsimp only at he
    rw [List.getD_eq_getElem _ _ (hlt hi), List.getD_eq_getElem _ _ (hlt hj)] at he
    exact hr.nodup_leftInvSeq.getElem_inj_iff.mp he
  rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
  congr 1
  ext t
  rw [cs.generators_wordProd, cs.leftInversions_wordProd hr, ← cs.generators_wordProd]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, (cs.mem_geodesicOffsets_iff_moved h ((P).mem_geodesicOffsets.mp hi).1).mp hi⟩
    change l.getD i 1 ∈ l
    rw [List.getD_eq_getElem _ _ (hlt hi)]
    exact List.getElem_mem _
  · rintro ⟨ht, hm⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (show t ∈ l from ht)
    have hi' : i < w.length := hl ▸ hi
    have he' : l.getD i 1 = t := (List.getD_eq_getElem _ _ hi).trans he
    refine ⟨i, (cs.mem_geodesicOffsets_iff_moved h hi').mpr ?_, he'⟩
    rw [← he'] at hm
    exact hm

end CoxeterSystem
