/-
Copyright (c) 2018 Mario Carneiro, 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, GXHI PTY LTD
-/
module

public import Mathlib.Computability.Partrec

/-!
# Computable folds, maps and universal tests over lists

**Source.** The corresponding primitive recursive results in
[Mathlib's Primrec.List](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Primrec/List.lean)
supply the signatures and the reductions to left folds, adapted here for
computable step functions. We prove the left fold using computable natural
recursion over the indices of the list.
-/

public section

namespace Computable

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  let step (a : α) (v : ℕ × σ) : σ :=
    Option.casesOn ((f a)[v.1]?) v.2 fun b => h a (v.2, b)
  have hs : Computable₂ step :=
    (option_casesOn (list_getElem?.comp (hf.comp fst) (fst.comp snd)) (snd.comp snd)
      (hh.comp (fst.comp fst) (((snd.comp snd).comp fst).pair snd)).to₂).to₂
  refine (nat_rec (list_length.comp hf) hg hs).of_eq fun a => ?_
  have he (n : ℕ) (hn : n ≤ (f a).length) :
      Nat.rec (g a) (fun i s => step a (i, s)) n =
        ((f a).take n).foldl (fun s b => h a (s, b)) (g a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < (f a).length := hn
      change step a (n, Nat.rec (g a) (fun i s => step a (i, s)) n) = _
      rw [ih hn'.le, List.take_succ_eq_append_getElem hn', List.foldl_append]
      simp [step, List.getElem?_eq_getElem hn']
  simpa using he _ le_rfl

theorem list_foldr {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b, s)) (g a) :=
  (list_foldl (list_reverse.comp hf) hg
    (hh.comp fst ((snd.pair fst).comp snd)).to₂).of_eq fun a => by simp [List.foldl_reverse]

theorem list_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) :=
  (list_foldr hf (const [])
    (list_cons.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq
      fun a => by induction f a <;> simp [*]

theorem list_all {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) : Computable fun a => (f a).all (p a) :=
  (list_foldr hf (const true)
    (Primrec.and.to_comp.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq
      fun a => by dsimp; induction f a <;> simp [*]

end Computable
