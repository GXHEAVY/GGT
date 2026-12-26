/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallRepresentation

/-!
# Bounding wall colors by counting vectors

**Source.** Compare
[Marberg, Lecture 7, pp. 3–4](https://www.math.hkust.edu.hk/~emarberg/teaching/2017/Math6150F/lectures/07_Math6150F_Spring2017.pdf#page=3)
on the geometric representation. In our field model one vector determines
the image of a reflection. We count these vectors to bound the first
failure of straightness.
-/

@[expose] public section

namespace CoxeterSystem.ReflectionData

variable {B W F : Type*} [Fintype B] [Group W] [Field F] {M : CoxeterMatrix B}
  (D : ReflectionData M F)

private def pairWith (v x : B → F) : F := ∑ i, v i * x i

private def imageBy (v x : B → F) (k : B) : F :=
  x k - pairWith v x * pairWith v (D.coeff k)

section Update

variable [DecidableEq B]

private def update (i : B) (v : B → F) (k : B) : F :=
  v k - if k = i then pairWith v (D.coeff i) else 0

private theorem pair_update (i : B) (v x : B → F) :
    pairWith (D.update i v) x = pairWith v x - pairWith v (D.coeff i) * x i := by
  simp only [pairWith, update, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp

private theorem pair_reflect (i : B) (v x : B → F) :
    pairWith v (D.reflect i x) = pairWith (D.update i v) x := by
  rw [pair_update]
  simp only [pairWith, reflect_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

private theorem conjugate_image (i : B) (v x : B → F) :
    D.reflect i (D.imageBy v (D.reflect i x)) = D.imageBy (D.update i v) x := by
  ext k
  rw [reflect_apply, imageBy, imageBy, imageBy, pair_reflect,
    D.pair_update i v (D.coeff k), reflect_self, reflect_apply, D.symmetric k i]
  ring

omit [DecidableEq B] in
private theorem exists_vector (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ v : B → F, ⇑(D.representation cs t) = D.imageBy v := by
  classical
  obtain ⟨w, i, rfl⟩ := ht
  obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
  clear hl
  induction l with
  | nil =>
    refine ⟨fun k ↦ if i = k then 1 else 0, ?_⟩
    ext x k
    simp [imageBy, pairWith, D.symmetric k i, reflect_apply, mul_comm]
  | cons j l ih =>
    obtain ⟨v, he⟩ := ih
    refine ⟨D.update j v, ?_⟩
    rw [wordProd_cons, mul_inv_rev, ← mul_assoc, mul_assoc (cs.simple j),
      mul_assoc (cs.simple j), inv_simple, map_mul, map_mul, representation_simple]
    funext x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he]
    exact D.conjugate_image j v x

end Update

include D

/-- Over a finite field, the number of possible direction vectors gives
a uniform power test. This avoids counting the whole permutation group. -/
theorem isStraight_iff [Fintype F] (cs : CoxeterSystem M W) (w : W) :
    cs.IsStraight w ↔ cs.length (w ^ (Fintype.card F ^ Fintype.card B + 1)) =
      (Fintype.card F ^ Fintype.card B + 1) * cs.length w := by
  classical
  refine ⟨fun hs ↦ hs _, fun he ↦ ?_⟩
  by_contra hs
  obtain ⟨q, hq, hf⟩ := cs.exists_first_failure hs
  obtain ⟨t, ht, hi, hh, _⟩ := cs.first_failure_chain hq hf
  let r (j : Fin q) := MulAut.conj (w ^ (j : ℕ)) t
  have hr (j : Fin q) : cs.IsReflection (r j) :=
    (cs.isReflection_conj_iff _ _).mpr (show cs.IsLeftInversion w t from ht).1
  choose v hv using fun j ↦ D.exists_vector cs (hr j)
  have hv' : Function.Injective v := by
    intro i j heq
    by_contra hij
    have cross := wallsCross_of_superElementary (hh i i.isLt).1 (hh j j.isLt).1
      (fun e ↦ hij (hi e)) (hh i i.isLt).2 (hh j j.isLt).2
    apply (D.preservesFiniteExponents cs).ne_of_cross cross
    have hco : ⇑(D.representation cs (r i)) = ⇑(D.representation cs (r j)) := by
      rw [hv, hv, heq]
    exact Equiv.ext (congrFun hco)
  have hle := Fintype.card_le_of_injective v hv'
  rw [Fintype.card_fin, Fintype.card_fun] at hle
  exact hf (cs.length_pow_eq_of_le (Nat.succ_le_succ hle) he)


end CoxeterSystem.ReflectionData
