/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff
import Mathlib.Data.List.GetD

/-!
# Inversions from parity of wall crossings

**Source.** Dyer, *On the weak order of Coxeter groups*,
[equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion set and its cocycle identity. We construct his action
directly on sets of group elements, using Mathlib's left inversion sequences.
For another Lean treatment of inversion sequences by strong exchange, see
[Lim](https://github.com/mlyean/lean-coxeter/blob/master/Coxeter/StrongExchange.lean).
-/

@[expose] public section

open Set
open scoped symmDiff

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private def oddLabels : List W → Set W
  | [] => ∅
  | t :: l => {t} ∆ oddLabels l

omit [Group W] in
private theorem oddLabels_append (l k : List W) :
    oddLabels (l ++ k) = oddLabels l ∆ oddLabels k := by
  induction l with
  | nil => simp [oddLabels, Set.symmDiff_def]
  | cons t l ih => rw [List.cons_append, oddLabels, ih, oddLabels, symmDiff_assoc]

private theorem oddLabels_map (x : W) (l : List W) :
    oddLabels (l.map (MulAut.conj x)) = MulAut.conj x '' oddLabels l := by
  induction l with
  | nil => simp [oddLabels]
  | cons t l ih =>
    rw [List.map_cons, oddLabels, ih, oddLabels, image_symmDiff (MulAut.conj x).injective,
      image_singleton]

omit [Group W] in
private theorem oddLabels_of_nodup {l : List W} (h : l.Nodup) :
    oddLabels l = {t | t ∈ l} := by
  induction l with
  | nil => simp [oddLabels]
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.nodup_cons.mp h
    rw [oddLabels, ih hl]
    have hd : Disjoint ({t} : Set W) {a | a ∈ l} := disjoint_singleton_left.mpr ht
    rw [hd.symmDiff_eq_sup]
    ext; simp

/-- The labels of the alternating word are a translate of consecutive
powers of the inverse rotation. -/
theorem alternating_label (i j : B) (n k : ℕ) (hk : k < 2 * n) :
    (cs.leftInvSeq (alternatingWord i j (2 * n)))[k]'(by simpa using hk) =
      cs.simple i * (cs.simple j * cs.simple i) ^ k := by
  rw [cs.getElem_leftInvSeq_alternatingWord i j n k hk, cs.prod_alternatingWord_eq_mul_pow,
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), Nat.mul_add_div (by decide : 2 > 0)]
  simp

/-- The first and second halves of the wall list agree around each defining relation. -/
theorem walls_twice (i j : B) :
    let m := M i j
    let l := cs.leftInvSeq (alternatingWord i j (2 * m))
    l.take m = l.drop m := by
  intro m l
  have hl : l.length = 2 * m := by simp [l]
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hl]
    omega
  intro k hk hk'
  rw [List.length_take, hl] at hk
  rw [List.getElem_take, List.getElem_drop]
  dsimp only [l]
  rw [cs.alternating_label i j m k (by omega),
    cs.alternating_label i j m (m + k) (by omega), pow_add]
  simp only [show (cs.simple j * cs.simple i) ^ m = 1 from cs.simple_mul_simple_pow' i j,
    one_mul]

/-- Toggle the current simple wall and transport all labels by conjugation. -/
private def flipWall (i : B) : Function.End (Set W) :=
  fun S ↦ {cs.simple i} ∆ (MulAut.conj (cs.simple i) '' S)

private def readWalls (l : List B) : Function.End (Set W) :=
  (l.map cs.flipWall).prod

private theorem readWalls_apply (l : List B) (S : Set W) :
    cs.readWalls l S =
      oddLabels (cs.leftInvSeq l) ∆ (MulAut.conj (cs.wordProd l) '' S) := by
  induction l with
  | nil =>
    change S = _
    simp [oddLabels, Set.symmDiff_def]
  | cons i l ih =>
    change {cs.simple i} ∆ (MulAut.conj (cs.simple i) '' cs.readWalls l S) = _
    rw [ih, leftInvSeq, oddLabels, oddLabels_map, wordProd_cons,
      image_symmDiff (MulAut.conj (cs.simple i)).injective, image_image,
      symmDiff_assoc, map_mul]
    rfl

private theorem readWalls_alternatingWord (i j : B) (n : ℕ) :
    cs.readWalls (alternatingWord i j (2 * n)) = (cs.flipWall i * cs.flipWall j) ^ n := by
  induction n with
  | zero => simp [readWalls, alternatingWord]
  | succ n ih =>
    rw [Nat.mul_succ, alternatingWord_succ' _ _ (2 * n + 1), alternatingWord_succ' _ _ (2 * n)]
    simp only [even_two, Even.mul_right, Nat.not_even_iff_odd.mpr (Even.add_one
      (Even.mul_right even_two n)), ↓reduceIte, pow_succ', ← ih]
    simp [readWalls, mul_assoc]

private theorem flipWall_liftable : M.IsLiftable cs.flipWall := by
  intro i j
  rw [← readWalls_alternatingWord]
  funext S
  rw [readWalls_apply]
  let l := cs.leftInvSeq (alternatingWord i j (2 * M i j))
  have h : oddLabels l = ∅ := by
    rw [← List.take_append_drop (M i j) l, oddLabels_append]
    exact Set.symmDiff_eq_empty.mpr (congrArg oddLabels (cs.walls_twice i j))
  have e : cs.wordProd (alternatingWord i j (2 * M i j)) = 1 := by
    rw [prod_alternatingWord_eq_mul_pow, ite_eq_left (Even.mul_right even_two _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), simple_mul_simple_pow, one_mul]
  change oddLabels l ∆ _ = S
  rw [h, e]
  simp [Set.symmDiff_def]

private def wallAction : W →* Function.End (Set W) :=
  cs.lift ⟨cs.flipWall, cs.flipWall_liftable⟩

private def wallParity (w : W) : Set W := cs.wallAction w ∅

private theorem wallAction_wordProd (l : List B) :
    cs.wallAction (cs.wordProd l) = cs.readWalls l := by
  induction l with
  | nil => simp [readWalls]
  | cons i l ih =>
    rw [wordProd_cons, map_mul, ih]
    simp [wallAction, readWalls]

private theorem wallParity_wordProd (l : List B) :
    cs.wallParity (cs.wordProd l) = oddLabels (cs.leftInvSeq l) := by
  rw [wallParity, wallAction_wordProd, readWalls_apply]
  simp [Set.symmDiff_def]

private theorem wallParity_mul (x y : W) :
    cs.wallParity (x * y) = cs.wallParity x ∆ (MulAut.conj x '' cs.wallParity y) := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective x
  rw [wallParity, map_mul, wallParity_wordProd]
  change cs.wallAction (cs.wordProd l) (cs.wallParity y) = _
  rw [wallAction_wordProd, readWalls_apply]

private theorem wallParity_mul_simple (x : W) (i : B) :
    cs.wallParity (x * cs.simple i) = cs.wallParity x ∆ {x * cs.simple i * x⁻¹} := by
  have e : cs.wallParity (cs.simple i) = {cs.simple i} := by
    simpa [oddLabels, Set.symmDiff_def] using cs.wallParity_wordProd [i]
  rw [wallParity_mul, e, image_singleton, MulAut.conj_apply]

private theorem mem_wallParity_mul_self (t x : W) :
    t ∈ cs.wallParity (t * x) ↔
      (t ∈ cs.wallParity t ∧ t ∉ cs.wallParity x ∨
        t ∈ cs.wallParity x ∧ t ∉ cs.wallParity t) := by
  have e : t ∈ MulAut.conj t '' cs.wallParity x ↔ t ∈ cs.wallParity x := by
    have he : MulAut.conj t t = t := by simp [MulAut.conj_apply, mul_assoc]
    constructor
    · rintro ⟨a, ha, hat⟩
      rwa [← (MulAut.conj t).injective (hat.trans he.symm)]
    · exact fun ht ↦ ⟨t, ht, he⟩
  rw [wallParity_mul, mem_symmDiff, e]

/-- A reflection reverses the sign of its own coordinate. -/
private theorem reflection_mem_wallParity {t : W} (ht : cs.IsReflection t) :
    t ∈ cs.wallParity t := by
  obtain ⟨u, i, he⟩ := ht
  have h : t * u = u * cs.simple i := by rw [he, mul_assoc, inv_mul_cancel, mul_one]
  have aux := cs.mem_wallParity_mul_self t u
  rw [h, wallParity_mul_simple, ← he, mem_symmDiff, mem_singleton_iff] at aux
  tauto

private theorem isLeftInversion_of_mem_wallParity {w t : W} (h : t ∈ cs.wallParity w) :
    cs.IsLeftInversion w t := by
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  rw [wallParity_wordProd, oddLabels_of_nodup hl.nodup_leftInvSeq] at h
  exact cs.isLeftInversion_of_mem_leftInvSeq hl h

/-- The walls separating the identity from w, indexed by reflections acting on the left. -/
def leftInversions (w : W) : Set W := {t | cs.IsLeftInversion w t}

private theorem leftInversions_eq_wallParity (w : W) :
    cs.leftInversions w = cs.wallParity w := by
  ext t
  refine ⟨fun ht ↦ ?_, cs.isLeftInversion_of_mem_wallParity⟩
  change cs.IsLeftInversion w t at ht
  by_contra hn
  have hm := (cs.mem_wallParity_mul_self t w).mpr
    (Or.inl ⟨cs.reflection_mem_wallParity ht.1, hn⟩)
  exact (ht.1.isLeftInversion_mul_right_iff.mp (cs.isLeftInversion_of_mem_wallParity hm)) ht

/-- Dyer's cocycle identity with left inversions and conjugation. -/
theorem leftInversions_mul (x y : W) :
    cs.leftInversions (x * y) =
      cs.leftInversions x ∆ (MulAut.conj x '' cs.leftInversions y) := by
  simp only [leftInversions_eq_wallParity, wallParity_mul]

/-- The inversion sequence of any reduced word lists all left inversions. -/
theorem leftInversions_wordProd {l : List B} (hl : cs.IsReduced l) :
    cs.leftInversions (cs.wordProd l) = {t | t ∈ cs.leftInvSeq l} := by
  rw [leftInversions_eq_wallParity, wallParity_wordProd, oddLabels_of_nodup hl.nodup_leftInvSeq]

theorem finite_leftInversions (w : W) : (cs.leftInversions w).Finite := by
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  rw [cs.leftInversions_wordProd hl]
  exact List.finite_toSet _

theorem ncard_leftInversions (w : W) : (cs.leftInversions w).ncard = cs.length w := by
  classical
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  rw [cs.leftInversions_wordProd hl, hl.eq,
    show {t | t ∈ cs.leftInvSeq l} = (↑(cs.leftInvSeq l).toFinset : Set W) by ext; simp,
    ncard_coe_finset, List.toFinset_card_of_nodup hl.nodup_leftInvSeq, length_leftInvSeq]

/-- A word is reduced exactly when its walk crosses no wall twice. -/
theorem isReduced_iff_nodup_leftInvSeq {l : List B} :
    cs.IsReduced l ↔ (cs.leftInvSeq l).Nodup := by
  classical
  refine ⟨fun h ↦ h.nodup_leftInvSeq, fun h ↦ ?_⟩
  rw [IsReduced, ← cs.ncard_leftInversions, leftInversions_eq_wallParity, wallParity_wordProd,
    oddLabels_of_nodup h,
    show {t | t ∈ cs.leftInvSeq l} = (↑(cs.leftInvSeq l).toFinset : Set W) by ext; simp,
    ncard_coe_finset, List.toFinset_card_of_nodup h, length_leftInvSeq]

/-- Strong exchange. A left inversion removes one letter from any
expression for the element, even if the expression is not reduced. -/
theorem eraseIdx_of_isLeftInversion {l : List B} {t : W}
    (h : cs.IsLeftInversion (cs.wordProd l) t) :
    ∃ j < l.length, t * cs.wordProd l = cs.wordProd (l.eraseIdx j) := by
  have mem : t ∈ cs.leftInversions (cs.wordProd l) := h
  rw [leftInversions_eq_wallParity, wallParity_wordProd] at mem
  have subset (s : List W) : oddLabels s ⊆ {r | r ∈ s} := by
    induction s with
    | nil => simp [oddLabels]
    | cons r s ih =>
      rw [oddLabels]
      apply symmDiff_subset_union.trans
      rintro a (ha | ha)
      · exact List.mem_cons.mpr (.inl ha)
      · exact List.mem_cons.mpr (.inr (ih ha))
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (subset _ mem)
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← he, ← List.getD_eq_getElem _ 1 hj, getD_leftInvSeq_mul_wordProd]

end CoxeterSystem
