/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.Star
public import GGT.Coxeter.Walls
public import GGT.Metric.Quadrangle

/-!
# Medians for right-angled Coxeter systems

**Sources.** [Genevois, Proposition 8.2, pp. 139–140](https://arxiv.org/pdf/1712.01618#page=140)
checks the quadrangle condition for graph products. We use reduced words and
the simple-reflection centralizer test. [Gaetz and Gao, Proposition 5.1](https://escholarship.org/content/qt0hz0g20z/qt0hz0g20z.pdf#page=12)
give the intersection formula for right weak meets. We derive it from
wall majority, comparing [Dos Santos, Hohlweg and Trufanov,
Proposition 3.11](https://arxiv.org/pdf/2604.18822#page=11) for the median and meet.
-/

@[expose] public section

open Set SimpleGraph
open scoped symmDiff

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem leftInversions_simple (i : B) : cs.leftInversions (cs.simple i) = {cs.simple i} := by
  have h : cs.IsReduced [i] := by simp [IsReduced, wordProd_cons, length_simple]
  simpa [wordProd_cons] using cs.leftInversions_wordProd h

/-- Removing one left descent preserves every distinct simple descent
in the right-angled case. -/
theorem left_descent_square (hr : M.IsRightAngled) {w : W} {i j : B}
    (hne : cs.simple i ≠ cs.simple j) (hi : cs.IsLeftDescent w i) (hj : cs.IsLeftDescent w j) :
    Commute (cs.simple j) (cs.simple i) ∧ cs.IsLeftDescent (cs.simple i * w) j := by
  obtain ⟨l, hl, he⟩ := cs.exists_isReduced (cs.simple i * w)
  have hw : cs.wordProd (i :: l) = w := by rw [wordProd_cons, ← he, simple_mul_simple_cancel_left]
  have hred : cs.IsReduced (i :: l) := by
    rw [IsReduced, hw, List.length_cons, ← hl.eq, ← he]
    exact (cs.isLeftDescent_iff.mp hi).symm
  have hmem : cs.simple j ∈ cs.leftInversions w :=
    (cs.isLeftInversion_simple_iff_isLeftDescent w j).mpr hj
  have hs : Commute (cs.simple j) (cs.simple i) := by
    rw [← hw, cs.leftInversions_wordProd hred] at hmem
    obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.mp (show cs.simple j ∈ cs.leftInvSeq (i :: l)
      from hmem)
    have hklen : k < (i :: l).length := by simpa using hk
    rw [cs.getElem_leftInvSeq _ k hklen] at hk'
    have ht := (cs.simple_mul_wordProd_eq_iff hr (i :: l)[k] (hred.take k) (j := j)).mp
      (by rw [← hk', inv_mul_cancel_right])
    cases k with
    | zero =>
      exact (hne (by simpa using hk')).elim
    | succ k =>
      rw [ht.1]
      exact ht.2 i (by simp)
  refine ⟨hs, (cs.isLeftInversion_simple_iff_isLeftDescent _ _).mp ?_⟩
  change cs.simple j ∈ cs.leftInversions (cs.simple i * w)
  rw [cs.leftInversions_mul, cs.leftInversions_simple, mem_symmDiff]
  exact Or.inr ⟨⟨_, hmem, by rw [MulAut.conj_apply, ← hs.eq, mul_inv_cancel_right]⟩,
    fun he ↦ hne (Eq.symm he)⟩

theorem dist_simpleCayley (x y : W) :
    (mulCayley (range cs.simple)).dist x y = cs.length (x⁻¹ * y) := by
  rw [cs.dist_eq_ncard_leftInversions, cs.ncard_symmDiff_leftInversions]

theorem adj_simpleCayley {x y : W} :
    (mulCayley (range cs.simple)).Adj x y ↔ ∃ i, y = x * cs.simple i := by
  rw [← dist_eq_one_iff_adj, cs.dist_simpleCayley, cs.length_eq_one_iff]
  exact exists_congr fun i ↦ inv_mul_eq_iff_eq_mul

theorem quadrangle_of_rightAngled (hr : M.IsRightAngled) :
    (mulCayley (range cs.simple)).QuadrangleCondition := by
  intro x a b z ea eb hab ha hb
  obtain ⟨i, rfl⟩ := cs.adj_simpleCayley.mp ea
  obtain ⟨j, rfl⟩ := cs.adj_simpleCayley.mp eb
  simp only [cs.dist_simpleCayley, mul_inv_rev, cs.inv_simple, mul_assoc] at ha hb
  obtain ⟨hc, hd⟩ := cs.left_descent_square hr (w := x⁻¹ * z) (i := i) (j := j)
    (fun e ↦ hab (congrArg (x * ·) e)) ha hb
  refine ⟨x * cs.simple i * cs.simple j, cs.adj_simpleCayley.mpr ⟨j, rfl⟩,
    cs.adj_simpleCayley.mpr ⟨i, by rw [mul_assoc, mul_assoc, hc.eq]⟩, ?_⟩
  simp only [cs.dist_simpleCayley, mul_inv_rev, cs.inv_simple, mul_assoc]
  exact hd

theorem isMedianGraph_of_rightAngled (hr : M.IsRightAngled) :
    (mulCayley (range cs.simple)).IsMedianGraph :=
  cs.isWallMap_leftInversions.isMedianGraph_of_quadrangle cs.generators.mulCayley_connected
    (cs.quadrangle_of_rightAngled hr)

/-- Right weak order, expressed by inclusion of left inversion sets. -/
def WeakPrefix (x y : W) : Prop := cs.leftInversions x ⊆ cs.leftInversions y

theorem weakPrefix_iff (x y : W) :
    cs.WeakPrefix x y ↔ cs.length x + cs.length (x⁻¹ * y) = cs.length y := by
  have c : (mulCayley (range cs.simple)).Connected := cs.generators.mulCayley_connected
  rw [WeakPrefix, ← cs.mem_vertexInterval_one_iff, c.mem_vertexInterval]
  simp only [cs.dist_simpleCayley, inv_one, one_mul]

theorem isMedianVertex_one_iff (x y m : W) :
    (mulCayley (range cs.simple)).IsMedianVertex x y 1 m ↔
      cs.leftInversions m = cs.leftInversions x ∩ cs.leftInversions y := by
  rw [cs.isWallMap_leftInversions.isMedianVertex_iff cs.generators.mulCayley_connected]
  simp [wallMajority]

theorem existsUnique_weakMeet (hr : M.IsRightAngled) (x y : W) :
    ∃! m, cs.leftInversions m = cs.leftInversions x ∩ cs.leftInversions y ∧
      ∀ v, cs.WeakPrefix v m ↔ cs.WeakPrefix v x ∧ cs.WeakPrefix v y := by
  obtain ⟨m, hm, _⟩ := (cs.isMedianGraph_of_rightAngled hr).median x y 1
  have he := (cs.isMedianVertex_one_iff x y m).mp hm
  refine ⟨m, ⟨he, fun v ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [WeakPrefix, he]
    exact subset_inter_iff
  · exact cs.isWallMap_leftInversions.injective cs.generators.mulCayley_connected
      (hv.1.trans he.symm)

end CoxeterSystem
