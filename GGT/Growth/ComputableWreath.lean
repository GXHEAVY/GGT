/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Computability.List
public import GGT.Growth.LampWordProblem

/-!
# Computability of the restricted wreath product word test

**Source.** Miasnikov, Vassileva and Weiß,
[Lemma 3.1 and Theorem 3.2](https://arxiv.org/pdf/1612.05954#page=7)
reduce the word problem to the two factors. For our prefix convention we prove
that the Boolean algorithm of `LampWordProblem` preserves Mathlib computability
on encoded lists of signed letters.
-/

public section

namespace RestrictedWreath

variable {ι κ : Type*} [Primcodable ι] [Primcodable κ]

private theorem primrec_inits {α : Type*} [Primcodable α] :
    Primrec (@List.inits α) := by
  have h : Primrec₂ fun (a : α) (l : List (List α)) =>
      [] :: l.map (fun t => a :: t) :=
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_map Primrec.snd
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]])
    (Primrec.comp h Primrec.snd).to₂).of_eq fun w => ?_
  dsimp
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons, List.inits_cons, ih]

theorem primrec_cursorWord : Primrec (@cursorWord ι κ) := by
  let step (a : (ι ⊕ κ) × Bool) (l : List (κ × Bool)) : List (κ × Bool) :=
    Sum.casesOn a.1 (fun _ => l) (fun j => (j, a.2) :: l)
  have h : Primrec₂ step :=
    (Primrec.sumCasesOn (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂
      (Primrec.list_cons.comp
        (Primrec.snd.pair ((Primrec.snd.comp Primrec.fst).comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).to₂).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const [])
    (Primrec.comp h Primrec.snd).to₂).of_eq fun w => ?_
  dsimp
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i | j, b⟩ := a <;> rw [List.foldr_cons, ih] <;> rfl

private abbrev Track (ι κ : Type*) := List (κ × Bool) × List (ι × Bool)

private def advance (test : List (κ × Bool) → Bool) (s : Track ι κ)
    (a : (ι ⊕ κ) × Bool) : Track ι κ :=
  Sum.casesOn a.1
    (fun i => bif test s.1 then (s.1, s.2 ++ [(i, a.2)]) else s)
    (fun j => ((j, !a.2) :: s.1, s.2))

variable {test : List (κ × Bool) → Bool}

open Computable in
private theorem computable_advance (ht : Computable test) :
    Computable₂ (@advance ι κ test) := by
  have h₁ : Computable₂ fun (v : Track ι κ × ((ι ⊕ κ) × Bool)) (i : ι) =>
      bif test v.1.1 then (v.1.1, v.1.2 ++ [(i, v.2.2)]) else v.1 :=
    (Computable.cond (ht.comp (fst.comp (fst.comp fst)))
      ((fst.comp (fst.comp fst)).pair
        (list_concat.comp (snd.comp (fst.comp fst)) (snd.pair (snd.comp (snd.comp fst)))))
      (fst.comp fst)).to₂
  have h₂ : Computable₂ fun (v : Track ι κ × ((ι ⊕ κ) × Bool)) (j : κ) =>
      ((j, !v.2.2) :: v.1.1, v.1.2) :=
    ((list_cons.comp (snd.pair (Primrec.not.to_comp.comp (snd.comp (snd.comp fst))))
      (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))).to₂
  exact (sumCasesOn (fst.comp snd) h₁ h₂).to₂

theorem computable_lampWord (ht : Computable test) :
    Computable₂ (@lampWord ι κ test) := by
  have he (w : List ((ι ⊕ κ) × Bool)) (v : List (κ × Bool)) (l : List (ι × Bool)) :
      (w.foldl (advance test) (v, l)).2 = l ++ lampWord test w v := by
    induction w generalizing v l with
    | nil => simp [lampWord]
    | cons a w ih =>
      obtain ⟨i | j, b⟩ := a
      · cases h : test v <;> simp [advance, lampWord, ih, h]
      · simp [advance, lampWord, ih]
  refine (Computable.snd.comp (Computable.list_foldl Computable.fst
    (Computable.snd.pair (Computable.const []))
    (Computable.comp (computable_advance ht) Computable.snd).to₂)).of_eq fun w => ?_
  simpa using he w.1 w.2 []

theorem computable_wreathWordTest {lampTest : List (ι × Bool) → Bool}
    (ha : Computable lampTest) (ht : Computable test) :
    Computable (wreathWordTest lampTest test) :=
  Primrec.and.to_comp.comp (ht.comp primrec_cursorWord.to_comp)
    (Computable.list_all primrec_inits.to_comp
      (ha.comp ((computable_lampWord ht).comp Computable.fst
        (primrec_cursorWord.to_comp.comp Computable.snd))).to₂)

theorem primrec_integerWordTest : Primrec integerWordTest := by
  let count (b : Bool) (w : List (Unit × Bool)) :=
    (w.map fun a => if a.2 = b then 1 else 0).sum
  have hc (b : Bool) : Primrec (count b) :=
    Primrec.list_sum (Primrec.list_map Primrec.id
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const b))
        (Primrec.const 1) (Primrec.const 0)).to₂)
  refine (Primrec.eq.comp (hc true) (hc false)).decide.of_eq fun w => ?_
  have he : (w.map fun a => if a.2 then (1 : ℤ) else -1).sum =
      (count true w : ℤ) - count false w := by
    induction w with
    | nil => simp [count]
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp [count] at ih ⊢ <;> omega
  simp [integerWordTest, he, sub_eq_zero]

theorem computable_wordTest (ht : Computable test) : Computable (wordTest test) :=
  computable_wreathWordTest primrec_integerWordTest.to_comp ht

end RestrictedWreath
