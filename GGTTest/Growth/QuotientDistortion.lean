/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Growth.QuotientDistortion
import GGT.Metric.Prod

/-!
# Testing the image of a finite factor

**Source.** Druţu and Kapovich,
[Proposition 8.98(4)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=306).
We test collapse of a nontrivial finite factor under projection, including
the case of a proper kernel in an infinite ambient group.
-/

-- The helpers for these examples are local to the tests.
set_option linter.privateModule false

open Group

private def allLetters (C : Type*) [Group C] : Generators C C where
  val := id
  closure_eq_top := by simp

variable {A C ι : Type*} [Group A] [Group C] [Finite C] [Nontrivial C]
  (P : Generators A ι) [Finite ι]

private theorem injRight (A C : Type*) [Group A] [Group C] :
    Function.Injective (MonoidHom.inr A C) :=
  fun _ _ e ↦ congrArg Prod.snd e

private theorem injUnit (A : Type*) [Group A] : Function.Injective (1 : Unit →* A) :=
  fun _ _ _ ↦ Subsingleton.elim _ _

example (r : ℕ) (hr : 0 < r) :
    (allLetters C).wordDistortion (P.prod (allLetters C)) (MonoidHom.inr A C)
      (injRight A C) r = 1 := by
  have h (x : C) : (allLetters C).wordLength x ≤ 1 :=
    ((allLetters C).wordLength_le_iff x).mpr ⟨[(x, true)], le_rfl, by simp [allLetters]⟩
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := (allLetters C).wordDistortion_max (P.prod (allLetters C))
      (MonoidHom.inr A C) (injRight A C) r
    exact hx.ge.trans (h x)
  · obtain ⟨x, hx⟩ := exists_ne (1 : C)
    refine (Nat.pos_of_ne_zero (mt (allLetters C).wordLength_eq_zero_iff.mp hx)).trans_le
      ((allLetters C).le_wordDistortion _ _ _ ?_)
    simpa [Generators.wordLength_prod] using (h x).trans hr

example (r : ℕ) :
    (allLetters Unit).wordDistortion P (1 : Unit →* A) (injUnit A) r = 0 := by
  obtain ⟨x, _, hx⟩ := (allLetters Unit).wordDistortion_max P (1 : Unit →* A) (injUnit A) r
  rw [← hx, Subsingleton.elim x 1, Generators.wordLength_one]

example :
    ¬ ∃ c : ℕ, 0 < c ∧ ∀ r, (allLetters C).wordDistortion (P.prod (allLetters C))
      (MonoidHom.inr A C) (injRight A C) r ≤
        c * (allLetters Unit).wordDistortion P (1 : Unit →* A) (injUnit A) (c * r) := by
  let q := MonoidHom.fst A C
  have : Finite q.ker :=
    Finite.of_injective (fun x : q.ker ↦ x.val.2) (by
      intro x y e
      have hx : x.val.1 = 1 := x.property
      have hy : y.val.1 = 1 := y.property
      exact Subtype.ext (Prod.ext (hx.trans hy.symm) e))
  have h := (allLetters C).wordDistortion_finiteKer (P.prod (allLetters C)) (allLetters Unit)
    P (MonoidHom.inr A C) (injRight A C) 1 (injUnit A) 1 q
    (fun x ↦ ⟨1, Subsingleton.elim _ _⟩) (fun x ↦ ⟨(x, 1), rfl⟩) (fun _ ↦ rfl)
  rw [Generators.wordDistortion_mul_iff _ _ _ _ _ _ _ _ h.1]
  exact fun k ↦ (not_nontrivial_iff_subsingleton.mpr inferInstance) (k inferInstance)

open QuotientGroup

example {B κ μ ν : Type*} [Group B] [Finite κ] [Finite μ] [Finite ν]
    (Q : Generators B κ) (f : A →* B) (hf : Function.Injective f)
    (N : Subgroup B) [N.Normal] [Finite N]
    (R : Generators (A ⧸ ((mk' N).comp f).ker) μ) (S : Generators (B ⧸ N) ν)
    [Nontrivial (A ⧸ ((mk' N).comp f).ker)] :
    ∃ c : ℕ, 0 < c ∧ ∀ r, P.wordDistortion Q f hf r ≤
      c * R.wordDistortion S (kerLift ((mk' N).comp f)) (kerLift_injective _) (c * r) :=
  (P.wordDistortion_mul_iff Q R S f hf _ _ (P.wordDistortion_quotient Q f hf N R S).1).mpr
    fun _ ↦ inferInstance
