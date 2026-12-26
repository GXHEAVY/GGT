/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Computability.List
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Computable enumeration, inversion and repetition of words

**Source.** Mathlib's [primitive recursive list operations](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Primrec/List.lean)
supply concatenation, maps and list flattening. We use these to enumerate all
words of bounded length and to operate on signed words using Mathlib's
[`FreeGroup.invRev`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/FreeGroup/Basic.lean#L523)
convention.
-/

@[expose] public section

namespace Computable

variable {α : Type*}

/-- Enumerate the words of length at most the given bound. Repeated letters in
the alphabet may cause duplicates in the enumeration. -/
def words (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap (fun a => (words alphabet n).map (a :: ·))

theorem words_mem_iff {alphabet : List α} (ha : ∀ a : α, a ∈ alphabet) (n : ℕ)
    (w : List α) : w ∈ words alphabet n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => simp [words, List.mem_flatMap, List.mem_map, ih, ha]

variable [Primcodable α]

theorem primrec_words : Primrec₂ (@words α) := by
  have h : Primrec₂ fun (l : List (List α)) (a : α) => l.map (a :: ·) :=
    (Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hs : Primrec₂ fun (l : List α) (p : ℕ × List (List α)) =>
      [] :: l.flatMap (fun a => p.2.map (a :: ·)) :=
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap Primrec.fst
      (h.comp ((Primrec.snd.comp Primrec.snd).comp Primrec.fst) Primrec.snd).to₂)).to₂
  refine (Primrec.nat_rec (Primrec.const [[]]) hs).of_eq fun l n => ?_
  induction n <;> simp [words, *]

theorem computable_words (alphabet : List α) : Computable (words alphabet) :=
  primrec_words.to_comp.comp (const alphabet) Computable.id

theorem invRev : Computable (@FreeGroup.invRev α) :=
  list_reverse.comp (list_map Computable.id
    ((fst.comp snd).pair (Primrec.not.to_comp.comp (snd.comp snd))).to₂)

theorem list_repeat :
    Computable₂ fun (u : List α) (k : ℕ) => (List.replicate k u).flatten := by
  have h : Primrec₂ fun (u : List α) (p : ℕ × List α) => u ++ p.2 :=
    (Primrec.list_append.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec (Primrec.const []) h).to_comp.of_eq fun x => ?_
  obtain ⟨u, k⟩ := x
  dsimp
  induction k <;> simp [List.replicate_succ, *]

end Computable
