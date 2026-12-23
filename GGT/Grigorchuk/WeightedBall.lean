/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.SchreierBall
public import GGT.Grigorchuk.WeightedLength
public import GGT.Growth.WordSphere

/-!
# Counting elements represented by words of bounded cost

**Source.** Laurent Bartholdi, [*The growth of Grigorchuk's torsion group*,
Lemma 2.1 and §4](https://arxiv.org/pdf/math/0012108#page=2).
We compare weighted and ordinary balls using the four involutive letters.
-/

@[expose] public section

namespace Grigorchuk

open InfiniteBinaryTree Group.Generators Set

/-- Forget signs, since each of the four letters is its own inverse. -/
theorem coe_wordProd (w : List (Letter × Bool)) :
    (letterGenerators.wordProd w).val = eval (w.map Prod.fst) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨x, b⟩ := p
    rw [wordProd_cons, Subgroup.coe_mul, ih]
    cases b
    · exact congrArg (· * eval (w.map Prod.fst)) x.toAut_inv
    · rfl

theorem mem_wordBall_iff (g : G) (r : ℕ) :
    letterGenerators.wordLength g ≤ r ↔ ∃ w : Word, w.length ≤ r ∧ eval w = g.val := by
  rw [wordLength_le_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, by simpa using hw, (coe_wordProd w).symm⟩
  · rintro ⟨w, hw, he⟩
    refine ⟨w.map (fun x ↦ (x, true)), by simpa using hw, Subtype.ext ?_⟩
    rw [coe_wordProd]
    simpa [Function.comp_def] using he

/-- Count distinct automorphisms, independently of how many spellings they have. -/
def weightedBall (n : ℕ) : Set TreeAut := {g | ∃ w : Word, cost w ≤ n ∧ eval w = g}

noncomputable def weightedGrowth (n : ℕ) := (weightedBall n).ncard

theorem weightedBall_subset (n : ℕ) :
    weightedBall n ⊆ G.subtype '' {g | letterGenerators.wordLength g ≤ n} := by
  rintro x ⟨w, hw, rfl⟩
  refine ⟨⟨_, mem_G_iff.mpr ⟨w, rfl⟩⟩, (mem_wordBall_iff _ _).mpr ?_, rfl⟩
  exact ⟨w, (cost_bounds w).1.trans hw, rfl⟩

theorem finite_weightedBall (n : ℕ) : (weightedBall n).Finite :=
  ((letterGenerators.finite_wordBall n).image _).subset (weightedBall_subset n)

theorem weightedGrowth_le (n : ℕ) : weightedGrowth n ≤ letterGenerators.wordGrowth n :=
  (ncard_le_ncard (weightedBall_subset n) ((letterGenerators.finite_wordBall n).image _)).trans_eq
    (ncard_image_of_injective _ G.subtype_injective)

theorem wordGrowth_le_weightedGrowth (n : ℕ) :
    letterGenerators.wordGrowth n ≤ weightedGrowth (3 * n) := by
  rw [wordGrowth, ← ncard_image_of_injective _ G.subtype_injective]
  refine ncard_le_ncard ?_ (finite_weightedBall _)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨w, hw, he⟩ := (mem_wordBall_iff g n).mp hg
  exact ⟨w, (cost_bounds w).2.trans (Nat.mul_le_mul_left 3 hw), he⟩

end Grigorchuk
