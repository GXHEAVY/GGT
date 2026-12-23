/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.WordProblem
public import GGT.GroupAction.SchreierBall

/-!
# Schreier balls for the first Grigorchuk group

**Source.** Yaroslav Vorobets,
[*Notes on the Schreier graphs of the Grigorchuk group*](https://arxiv.org/abs/1112.4574),
§7, describes the action on the binary tree. We compute the distance and ball sizes
on level three directly from the action.

Use the four letters as a generating family and act on all vertices of the rooted
binary tree. Every move preserves the level, so we can work directly with lists of bits.
-/

@[expose] public section

namespace Grigorchuk

instance : Fintype Letter :=
  .ofList [.a, .b, .c, .d] (by intro l; cases l <;> simp)

/-- Evaluation of tree automorphisms on finite binary words. -/
scoped instance : MulAction G InfiniteBinaryTree where
  smul g v := g.val v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma Letter.range_toAut : Set.range Letter.toAut = generators := by
  ext g
  simp only [Set.mem_range, generators, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, rfl⟩
    cases l <;> simp [toAut]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.c, rfl⟩, ⟨.d, rfl⟩]

/-- The standard generating family, indexed by the letters used in the word problem. -/
def letterGenerators : Group.Generators G Letter where
  val l := ⟨l.toAut, l.toAut_mem_G⟩
  closure_eq_top := by
    apply Subgroup.map_injective G.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    change Subgroup.closure (Set.range Letter.toAut) = G
    rw [Letter.range_toAut]
    rfl

/-- The siblings 111 and 110 are seven generator steps apart. -/
theorem mem_schreierBall_111_110 (r : ℕ) :
    [1, 1, 0] ∈ letterGenerators.schreierBall ([1, 1, 1] : InfiniteBinaryTree) r ↔ 7 ≤ r := by
  constructor
  · intro h
    by_contra! hr
    have h6 := letterGenerators.schreierBall_mono _ (show r ≤ 6 by omega) h
    rw [← Group.Generators.mem_schreierBallFinset] at h6
    exact absurd h6 (by decide +kernel)
  · intro hr
    apply letterGenerators.schreierBall_mono _ hr
    rw [← Group.Generators.mem_schreierBallFinset]
    decide +kernel

/-- Starting at 111, each step adds one point until the ball contains eight points. -/
theorem ncard_schreierBall_111 (r : ℕ) :
    (letterGenerators.schreierBall ([1, 1, 1] : InfiniteBinaryTree) r).ncard = min (r + 1) 8 := by
  rcases le_or_gt 7 r with h | h
  · have hstop : letterGenerators.schreierBall ([1, 1, 1] : InfiniteBinaryTree) (7 + 1) =
        letterGenerators.schreierBall ([1, 1, 1] : InfiniteBinaryTree) 7 := by
      rw [← Group.Generators.coe_schreierBallFinset, ← Group.Generators.coe_schreierBallFinset]
      exact congrArg (fun s : Finset InfiniteBinaryTree ↦ (s : Set InfiniteBinaryTree))
        (by decide +kernel)
    rw [letterGenerators.schreierBall_eq_of_succ_eq hstop h, min_eq_right (by omega),
      ← Group.Generators.coe_schreierBallFinset, Set.ncard_coe_finset]
    decide +kernel
  · have counts : ∀ i : Fin 7,
        (letterGenerators.schreierBallFinset ([1, 1, 1] : InfiniteBinaryTree) i.val).card =
          i.val + 1 := by decide +kernel
    rw [min_eq_left (by omega), ← Group.Generators.coe_schreierBallFinset,
      Set.ncard_coe_finset]
    exact counts ⟨r, h⟩

/-- Every positive-radius ball about 111 has fewer points than the corresponding word
ball has elements. Already the generator `b` fixes 111 but is nontrivial. -/
theorem ncard_schreierBall_111_lt {r : ℕ} (hr : 0 < r) :
    (letterGenerators.schreierBall ([1, 1, 1] : InfiniteBinaryTree) r).ncard <
      {g | letterGenerators.wordLength g ≤ r}.ncard := by
  apply lt_of_le_of_ne (letterGenerators.ncard_schreierBall_le _ _)
  intro heq
  have hb : letterGenerators.wordLength (letterGenerators.val .b) ≤ 1 := by
    simpa using letterGenerators.wordLength_wordProd_le [(.b, true)]
  have h := (letterGenerators.ncard_schreierBall_eq_iff _ _).mp heq
    (letterGenerators.val .b) (by rfl) (hb.trans (by omega))
  exact b_ne_one (congrArg Subtype.val h)

end Grigorchuk
