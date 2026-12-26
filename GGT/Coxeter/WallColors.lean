/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Straight

/-!
# Separating crossing walls by their images in a group

**Source.** Compare [Dranishnikov and Schroeder, p. 320](https://ems.press/content/serial-article-files/29477?nt=1#page=10)
on partitions of Coxeter walls into families associated to trees.
Here we prove a criterion directly from the presentation. A homomorphism
preserving the finite exponents of pairs of simple reflections separates
any two crossing walls. We test two labels with noncommuting involutions.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace CoxeterSystem

variable {B W H : Type*} [Group W] [Group H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

/-- Images of simple reflections realise the prescribed finite exponents.
No condition on the images of pairs with exponent zero is required. -/
def PreservesFiniteExponents (f : W →* H) : Prop :=
  ∀ i j, M i j ≠ 0 → orderOf (f (cs.simple i) * f (cs.simple j)) = M i j

/-- All four sectors of the two walls are populated. The identity
already belongs to the sector where neither label is present. -/
def WallsCross (t u : W) : Prop :=
  (∃ x, t ∈ cs.leftInversions x ∧ u ∉ cs.leftInversions x) ∧
  (∃ y, u ∈ cs.leftInversions y ∧ t ∉ cs.leftInversions y) ∧
  ∃ z, t ∈ cs.leftInversions z ∧ u ∈ cs.leftInversions z

variable {cs} {f : W →* H} (hf : cs.PreservesFiniteExponents f)

include hf in
private theorem injOn_half_braid (i j : B) :
    let m := M i j
    let l := cs.leftInvSeq (alternatingWord i j (2 * m))
    InjOn f {t | t ∈ l.take m} := by
  intro m l a ha b hb he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
  have hl : l.length = 2 * m := by simp [l]
  have hk0 : k < m := by rw [List.length_take] at hk; omega
  have hr0 : r < m := by rw [List.length_take] at hr; omega
  rw [List.getElem_take, List.getElem_take] at he
  dsimp only [l] at he
  rw [cs.alternating_label i j m k (by omega), cs.alternating_label i j m r (by omega),
    map_mul, map_mul, mul_left_cancel_iff, map_pow, map_pow, map_mul] at he
  have ho : orderOf (f (cs.simple j) * f (cs.simple i)) = m := by
    rw [hf j i (by rw [M.symmetric]; exact (Nat.zero_lt_of_lt hk0).ne'), M.symmetric]
  have e := pow_inj_mod.mp he
  rw [ho, Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hr0] at e
  subst r
  rfl

section Word

variable {K : Type*} [Group K] (mark : W → K)

private def readMark (cs : CoxeterSystem M W) (i : B) : Function.End (W → K) :=
  fun g x ↦ mark (MulAut.conj x (cs.simple i)) * g (x * cs.simple i)

private theorem readMark_apply (cs : CoxeterSystem M W) (l : List B) (g : W → K) (x : W) :
    (l.map (cs.readMark mark)).prod g x =
      (((cs.leftInvSeq l).map (MulAut.conj x)).map mark).prod * g (x * cs.wordProd l) := by
  induction l generalizing x with
  | nil => simp; rfl
  | cons i l ih =>
    change mark (MulAut.conj x (cs.simple i)) * (l.map (cs.readMark mark)).prod g
      (x * cs.simple i) = _
    rw [ih, wordProd_cons, leftInvSeq, List.map_cons, List.map_cons, List.prod_cons,
      List.map_map, map_mul, mul_assoc, mul_assoc]
    simp only [List.map_map]
    rfl

private theorem readMark_alternatingWord (cs : CoxeterSystem M W) (i j : B) (n : ℕ) :
    ((alternatingWord i j (2 * n)).map (cs.readMark mark)).prod =
      (cs.readMark mark i * cs.readMark mark j) ^ n := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih =>
    rw [Nat.mul_succ, alternatingWord_succ' _ _ (2 * n + 1), alternatingWord_succ' _ _ (2 * n)]
    simp only [even_two, Even.mul_right, Nat.not_even_iff_odd.mpr (Even.add_one
      (Even.mul_right even_two n)), ↓reduceIte, pow_succ', ← ih]
    simp [mul_assoc]

omit [Group W] in
private theorem mark_prod_sq (hs : ∀ t, mark t * mark t = 1) (l : List W)
    (hc : ∀ t ∈ l, ∀ u ∈ l, Commute (mark t) (mark u)) :
    (l.map mark).prod * (l.map mark).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hm : Commute (mark a) (l.map mark).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      exact hc _ List.mem_cons_self _ (List.mem_cons_of_mem _ hu)
    have hr := ih (fun t ht u hu ↦ hc t (List.mem_cons_of_mem _ ht) u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons, List.prod_cons, ← sq, hm.mul_pow, sq, sq, hs, hr, one_mul]

variable (hs : ∀ t, mark t * mark t = 1)
  (hc : ∀ t u, f t ≠ f u → Commute (mark t) (mark u))

include hf hs hc

private theorem readMark_liftable : M.IsLiftable (cs.readMark mark) := by
  intro i j
  rw [← cs.readMark_alternatingWord]
  funext g x
  rw [cs.readMark_apply]
  let m := M i j
  let l := cs.leftInvSeq (alternatingWord i j (2 * m))
  have he : cs.wordProd (alternatingWord i j (2 * m)) = 1 := by
    rw [prod_alternatingWord_eq_mul_pow, ite_eq_left (Even.mul_right even_two _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), simple_mul_simple_pow, one_mul]
  have hd : l.take m = l.drop m := cs.walls_twice i j
  change ((l.map (MulAut.conj x)).map mark).prod * g (x * cs.wordProd _) = g x
  rw [he, mul_one, ← List.take_append_drop m l, ← hd, List.map_append, List.map_append,
    List.prod_append, mark_prod_sq mark hs, one_mul]
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  by_cases h : f a' = f b'
  · have e := injOn_half_braid hf i j ha' hb' h
    rw [e]
  · apply hc
    simpa [MulAut.conj_apply] using h

private theorem lift_mark_apply (l : List B) (g : W → K) (x : W) :
    cs.lift ⟨cs.readMark mark, readMark_liftable hf mark hs hc⟩ (cs.wordProd l) g x =
      (((cs.leftInvSeq l).map (MulAut.conj x)).map mark).prod * g (x * cs.wordProd l) := by
  rw [← cs.readMark_apply]
  suffices cs.lift ⟨cs.readMark mark, readMark_liftable hf mark hs hc⟩ (cs.wordProd l) =
      (l.map (cs.readMark mark)).prod by rw [this]
  induction l with
  | nil => simp
  | cons i l ih => rw [wordProd_cons, map_mul, ih, lift_apply_simple, List.map_cons, List.prod_cons]

omit hf hs hc [Group W] in
private theorem prod_eq_mark {l : List W} (hn : l.Nodup) {a : W} (ha : a ∈ l)
    (ho : ∀ t ∈ l, t ≠ a → mark t = 1) : (l.map mark).prod = mark a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons]
    by_cases h : b = a
    · subst b
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact ho t (List.mem_cons_of_mem _ ht) (fun e ↦ hb (e ▸ ht))
    · rw [ho b List.mem_cons_self h, one_mul]
      exact ih hn ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
        (fun t ht ↦ ho t (List.mem_cons_of_mem _ ht))

/-- Record products of the chosen marks along paths. If just one
marked label separates x from y then its mark determines the change. -/
private theorem exists_mark_product :
    ∃ F : W → K, ∀ x y t, t ∈ cs.leftInversions x ∆ cs.leftInversions y →
      (∀ u ∈ cs.leftInversions x ∆ cs.leftInversions y, u ≠ t → mark u = 1) →
      F y = F x * mark t := by
  let L := cs.lift ⟨cs.readMark mark, readMark_liftable hf mark hs hc⟩
  refine ⟨fun x ↦ L x (fun _ ↦ 1) 1, fun x y t ht hu ↦ ?_⟩
  obtain ⟨l, _, hl⟩ := cs.exists_isReduced x
  obtain ⟨k, hk, he⟩ := cs.exists_isReduced (x⁻¹ * y)
  let p := (cs.leftInvSeq k).map (MulAut.conj x)
  have hm : cs.leftInversions x ∆ cs.leftInversions y = {t | t ∈ p} := by
    rw [cs.symmDiff_leftInversions, he, cs.leftInversions_wordProd hk]
    ext
    simp [p]
  rw [hm] at ht hu
  have hp : (p.map mark).prod = mark t :=
    prod_eq_mark mark (hk.nodup_leftInvSeq.map (MulAut.conj x).injective) ht hu
  let g : W → K := fun _ ↦ 1
  have hx : L (x⁻¹ * y) g x = mark t := by
    rw [he]
    exact (lift_mark_apply hf mark hs hc k g x).trans (by simpa [g, p] using hp)
  have hs' (b : W → K) : L x b 1 = L x g 1 * b x := by
    rw [hl]
    have e := lift_mark_apply hf mark hs hc l b 1
    have e' := lift_mark_apply hf mark hs hc l g 1
    change L _ _ _ = _ at e e'
    rw [e, e', one_mul, show g (cs.wordProd l) = 1 from rfl, mul_one]
  have hy : L y = L x * L (x⁻¹ * y) := by rw [← map_mul, mul_inv_cancel_left]
  change L y g 1 = L x g 1 * mark t
  rw [hy]
  exact (hs' (L (x⁻¹ * y) g)).trans (by rw [hx])

end Word

include hf in
/-- Two crossing walls have different colors in every representation
realising the finite simple-pair orders. -/
theorem PreservesFiniteExponents.ne_of_cross {t u : W} (h : cs.WallsCross t u) : f t ≠ f u := by
  classical
  intro he
  obtain ⟨⟨x, hxt, hxu⟩, ⟨y, hyu, hyt⟩, z, hzt, hzu⟩ := h
  have htu : t ≠ u := fun h ↦ hxu (h ▸ hxt)
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let mark (r : W) := if r = t then a else if r = u then b else 1
  have hm (r s : W) (hrs : f r ≠ f s) : Commute (mark r) (mark s) := by
    by_cases hr : r = t ∨ r = u
    · have hfr : f r = f t := by rcases hr with rfl | rfl <;> simp [he]
      have hs : s ≠ t := fun h ↦ hrs (h ▸ hfr)
      have hs' : s ≠ u := fun h ↦ hrs (h ▸ hfr.trans he)
      rw [show mark s = 1 by simp [mark, hs, hs']]
      exact Commute.one_right _
    · rw [show mark r = 1 by simp [mark, not_or.mp hr |>.1, not_or.mp hr |>.2]]
      exact Commute.one_left _
  have hsq (r : W) : mark r * mark r = 1 := by
    unfold mark
    split_ifs <;> decide
  obtain ⟨F, hF⟩ := exists_mark_product hf mark hsq hm
  have sep (x y : W) (ht : t ∈ cs.leftInversions x ∆ cs.leftInversions y)
      (hu : u ∉ cs.leftInversions x ∆ cs.leftInversions y) : F y = F x * a := by
    rw [hF x y t ht, show mark t = a by simp [mark]]
    intro r hr hrt
    have hru : r ≠ u := fun h ↦ hu (h ▸ hr)
    simp [mark, hrt, hru]
  have sep' (x y : W) (hu : u ∈ cs.leftInversions x ∆ cs.leftInversions y)
      (ht : t ∉ cs.leftInversions x ∆ cs.leftInversions y) : F y = F x * b := by
    rw [hF x y u hu, show mark u = b by simp [mark, htu.symm]]
    intro r hr hru
    have hrt : r ≠ t := fun h ↦ ht (h ▸ hr)
    simp [mark, hrt, hru]
  have hx := sep 1 x (by simp [mem_symmDiff, hxt]) (by simp [mem_symmDiff, hxu])
  have hy := sep' 1 y (by simp [mem_symmDiff, hyu]) (by simp [mem_symmDiff, hyt])
  have hz := sep' x z (by simp [mem_symmDiff, hxu, hzu]) (by simp [mem_symmDiff, hxt, hzt])
  have hz' := sep y z (by simp [mem_symmDiff, hyt, hzt]) (by simp [mem_symmDiff, hyu, hzu])
  rw [hx, mul_assoc] at hz
  rw [hy, mul_assoc] at hz'
  exact (show a * b ≠ b * a by decide) (mul_left_cancel (hz.symm.trans hz'))

variable {t u : W}

private theorem sector_of_superElementary (ht : cs.IsSuperElementary t) (hne : t ≠ u) :
    ∃ x, t ∈ cs.leftInversions x ∧ u ∉ cs.leftInversions x := by
  obtain ⟨x, y, h⟩ := ht
  have he : t ∈ cs.leftInversions x ∩ cs.leftInversions y := by simp [h]
  by_cases hx : u ∈ cs.leftInversions x
  · refine ⟨y, he.2, fun hy ↦ ?_⟩
    have hu : u ∈ cs.leftInversions x ∩ cs.leftInversions y := ⟨hx, hy⟩
    rw [h, mem_singleton_iff] at hu
    exact hne hu.symm
  · exact ⟨x, he.1, hx⟩

/-- The super-elementary inversions of any single element cross pairwise. -/
theorem wallsCross_of_superElementary (ht : cs.IsSuperElementary t) (hu : cs.IsSuperElementary u)
    (hne : t ≠ u) {z : W} (hzt : t ∈ cs.leftInversions z) (hzu : u ∈ cs.leftInversions z) :
    cs.WallsCross t u :=
  ⟨sector_of_superElementary ht hne, sector_of_superElementary hu hne.symm, z, hzt, hzu⟩

include hf

/-- Each inversion has a color with a positive return time at most k
under conjugation by the image of w. One power test at k + 1 suffices. -/
theorem PreservesFiniteExponents.isStraight_iff_of_return (w : W) (k : ℕ)
    (h : ∀ t ∈ cs.leftInversions w, ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ Commute (f w ^ j) (f t)) :
    cs.IsStraight w ↔ cs.length (w ^ (k + 1)) = (k + 1) * cs.length w := by
  refine ⟨fun hs ↦ hs _, fun he ↦ ?_⟩
  by_contra hs
  obtain ⟨q, hq, hfq⟩ := cs.exists_first_failure hs
  obtain ⟨t, ht, hi, hh, _⟩ := cs.first_failure_chain hq hfq
  obtain ⟨j, hj, hjk, hc⟩ := h t ht
  have hkj : k < q := lt_of_not_ge fun hqk ↦ hfq (cs.length_pow_eq_of_le (by omega) he)
  let r (i : ℕ) := MulAut.conj (w ^ i) t
  have h0 : 0 < q := by omega
  have hjq : j < q := by omega
  have hne : r j ≠ r 0 := by
    intro e
    have hu : (⟨j, hjq⟩ : Fin q) = ⟨0, h0⟩ := hi e
    exact hj.ne' (congrArg Fin.val hu)
  have cross := wallsCross_of_superElementary (hh j hjq).1 (hh 0 h0).1 hne
    (hh j hjq).2 (hh 0 h0).2
  apply hf.ne_of_cross cross
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_pow, hc.eq]
  simp [mul_assoc]

/-- In particular, if the image of w has finite order d, it suffices to
test the single power d + 1. -/
theorem PreservesFiniteExponents.isStraight_iff_orderOf (w : W) (h : IsOfFinOrder (f w)) :
    cs.IsStraight w ↔
      cs.length (w ^ (orderOf (f w) + 1)) = (orderOf (f w) + 1) * cs.length w := by
  apply hf.isStraight_iff_of_return
  intro t _
  exact ⟨orderOf (f w), h.orderOf_pos, le_rfl, by rw [pow_orderOf_eq_one]; exact .one_left _⟩

/-- A single uniform cutoff from a finite group realising the diagram's
finite exponents. No enumeration of super-elementary reflections is needed. -/
theorem PreservesFiniteExponents.isStraight_iff_card [Finite H] (w : W) :
    cs.IsStraight w ↔
      cs.length (w ^ (Nat.card H + 1)) = (Nat.card H + 1) * cs.length w := by
  apply hf.isStraight_iff_of_return
  intro t _
  exact ⟨orderOf (f w), orderOf_pos _, orderOf_le_card, by
    rw [pow_orderOf_eq_one]
    exact .one_left _⟩


end CoxeterSystem
