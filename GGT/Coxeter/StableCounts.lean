/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableColors
public import GGT.Coxeter.RightAngled
import Mathlib.Data.List.Count
import Mathlib.Data.ZMod.Basic

/-!
# A right-angled speed formula from letter counts at two powers

**Source.** [Green's normal form theorem via Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
relates reduced expressions by syllable shuffles in graph products.
We derive a speed formula by coloring each wall with the corresponding
generator. We use arbitrary reduced expressions for x and x², with no
cyclic condition on either expression.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W H : Type*} [Group W] [CommGroup H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private theorem map_leftInvSeq_comm (f : W →* H) (l : List B) :
    (cs.leftInvSeq l).map f = l.map (f ∘ cs.simple) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : f ∘ MulAut.conj (cs.simple i) = f := by
      ext t
      rw [Function.comp_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
        mul_comm _ (f t), mul_inv_cancel_right]
    rw [leftInvSeq, List.map_cons, List.map_map, h, ih, List.map_cons]
    rfl

private theorem colorLength_eq_count [DecidableEq B] (f : W →* H)
    (hf : Function.Injective (f ∘ cs.simple)) {l : List B} (hl : cs.IsReduced l) (i : B) :
    cs.colorLength f (f (cs.simple i)) (cs.wordProd l) = l.count i := by
  classical
  let p (t : W) := f t == f (cs.simple i)
  have hs : cs.inversionsOfColor f (f (cs.simple i)) (cs.wordProd l) =
      (↑((cs.leftInvSeq l).filter p).toFinset : Set W) := by
    rw [inversionsOfColor, cs.leftInversions_wordProd hl]
    ext t
    simp [p]
  rw [colorLength, hs, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hl.nodup_leftInvSeq.filter p), ← List.countP_eq_length_filter,
    ← List.count_map_of_injective l _ hf, ← cs.map_leftInvSeq_comm]
  rw [List.count, List.countP_map]
  rfl

variable [DecidableEq B]

private def parityLetter (i : B) : B → Multiplicative (ZMod 2) :=
  fun j ↦ if i = j then Multiplicative.ofAdd 1 else 1

private theorem parityLetter_sq (i : B) : parityLetter i * parityLetter i = 1 := by
  ext j
  rw [Pi.mul_apply, Pi.one_apply]
  unfold parityLetter
  split <;> decide

private theorem parityLetter_injective : Function.Injective (parityLetter : B → _) := by
  intro i j he
  by_contra hij
  have h := congrFun he i
  simp only [parityLetter, ite_eq_right (Ne.symm hij)] at h
  exact (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide) h

/-- Count positive increases separately for each generator. The first list
is reduced for x, the second is reduced for x². -/
def squareCount (l k : List B) : ℕ :=
  ∑ i ∈ l.toFinset, (k.count i - l.count i)

theorem stableWordLength_eq_squareCount (hr : M.IsRightAngled) {l k : List B}
    (hl : cs.IsReduced l) (hk : cs.IsReduced k)
    (he : cs.wordProd k = cs.wordProd l ^ 2) :
    cs.generators.stableWordLength (cs.wordProd l) = squareCount l k := by
  classical
  have hs := liftable_of_rightAngled hr parityLetter parityLetter_sq
    (fun _ _ _ ↦ Commute.all _ _)
  let f := cs.lift ⟨parityLetter, hs⟩
  have hs' (i : B) : f (cs.simple i) = parityLetter i := cs.lift_apply_simple hs _
  have hi : Function.Injective (f ∘ cs.simple) := by
    simpa only [show f ∘ cs.simple = parityLetter from funext hs'] using
      (parityLetter_injective (B := B))
  have hf : cs.PreservesFiniteExponents f := by
    intro i j hm
    by_cases hij : i = j
    · subst j
      rw [hs', parityLetter_sq]
      simp
    rw [(hr _ _ hij).resolve_left hm]
    apply orderOf_eq_prime
    · rw [(Commute.all _ _).mul_pow, ← map_pow, ← map_pow, cs.simple_sq, cs.simple_sq]
      simp
    · intro h
      apply hij
      apply hi
      change f (cs.simple i) = f (cs.simple j)
      simpa [← map_inv, cs.inv_simple] using (mul_eq_one_iff_eq_inv.mp h)
  let C := l.toFinset.image (f ∘ cs.simple)
  have hm : ∀ t ∈ cs.leftInversions (cs.wordProd l), f t ∈ C := by
    rw [cs.leftInversions_wordProd hl]
    intro t ht
    have h := List.mem_map_of_mem (f := f) (show t ∈ cs.leftInvSeq l from ht)
    rw [cs.map_leftInvSeq_comm] at h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, he⟩
  rw [hf.stableWordLength_of_colors (fun _ ↦ Commute.all _ _) hm, ← he, squareCount]
  congr 1
  rw [show C = _ from rfl, Finset.sum_image hi.injOn]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg₂ Nat.sub
    (cs.colorLength_eq_count f hi hk i) (cs.colorLength_eq_count f hi hl i)


end CoxeterSystem
