/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.SparseOrders

/-!
# Computability of bounded observations

**Source.** Mathlib's [PartrecCode][source] proves `primrec_evaln` for the bounded
interpreter. We combine it with finite maxima and minimisation for predicates
whose search terminates to prove computability of the two-input approximation.

[source]: https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/PartrecCode.lean
-/

public section

namespace SparseOrders

open Nat.Partrec

private theorem computable_find {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    [DecidableRel p] (hp : PrimrecRel p) (h : ∀ a, ∃ k, p a k) :
    Computable fun a ↦ Nat.find (h a) := by
  refine (Partrec.rfind hp.decide.to_comp.partrec₂).of_eq ?_
  intro a
  apply Part.eq_some_iff.mpr
  refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
  · simp [Nat.find_spec (h a)]
  · intro k hk
    simp [Nat.find_min (h a) hk]

private theorem primrec_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun m n : ℕ ↦ ¬ n % m = 0 ∨ m = 1) :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
      (Primrec.const 0)).not.or (Primrec.eq.comp Primrec.fst (Primrec.const 1))).primrecRel
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, id_eq, imp_iff_not_or]

private theorem primrec_limit : Primrec fun n : ℕ ↦ 4 * n + 6 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem primrec_program : Primrec program :=
  (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)

private theorem primrec_eval : Primrec₂ fun x : ℕ × ℕ ↦ Code.evaln x.2 (program x.1) :=
  Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair
      (primrec_program.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)

theorem primrec_ready : Primrec₂ ready :=
  Primrec.list_all (Primrec.list_range.comp (primrec_limit.comp Primrec.fst))
    (Primrec.option_isSome.comp primrec_eval).to₂

private theorem primrec_output : Primrec₂ fun x : ℕ × ℕ ↦ output x.1 x.2 :=
  (Primrec.option_getD.comp primrec_eval (Primrec.const 0)).to₂

private theorem primrec_sup : Primrec₂ fun (x : ℕ × ℕ) (m : ℕ) ↦
    (Finset.range m).sup (output x.1 x.2) := by
  have h : Primrec₂ fun (x : ℕ × ℕ) (y : ℕ × ℕ) ↦ max (output x.1 x.2 y.1) y.2 :=
    (Primrec.nat_max.comp
      (primrec_output.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec (Primrec.const (0 : ℕ)) h).of_eq ?_
  intro x m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.sup_insert]
    exact congrArg (max (output x.1 x.2 m)) ih

theorem primrec_bound : Primrec₂ bound :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_max.comp Primrec.snd
    (primrec_sup.comp Primrec.id (primrec_limit.comp Primrec.fst)))

theorem computable_primeAt : Computable₂ primeAt := by
  have h : PrimrecRel fun (x : ℕ × ℕ) (p : ℕ) ↦ bound x.1 x.2 + 1 ≤ p ∧ Nat.Prime p :=
    ((Primrec.nat_le.comp (Primrec.succ.comp (Primrec.comp primrec_bound Primrec.fst))
      Primrec.snd).and (primrec_prime.comp Primrec.snd)).primrecRel
  exact computable_find h (fun x ↦ Nat.exists_infinite_primes (bound x.1 x.2 + 1))

private theorem ready_search (x : ℕ × ℕ) :
    ∃ k, ready x.1 k = true ∨ ¬ ready x.1 x.2 = true :=
  ⟨x.2, em _⟩

private theorem computable_search : Computable fun x ↦ Nat.find (ready_search x) := by
  apply computable_find
  exact ((Primrec.eq.comp (primrec_ready.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.const true)).or (Primrec.eq.comp (Primrec.comp primrec_ready Primrec.fst)
      (Primrec.const true)).not).primrecRel

/-- Bounded observations are computable in both the index and the requested precision.
No decision about eventual success is used. -/
theorem computable_approx : Computable₂ approx := by
  refine (Computable.cond (Primrec.to_comp primrec_ready)
    (computable_primeAt.comp Computable.fst computable_search) (Computable.const 0)).of_eq ?_
  intro x
  rw [Bool.cond_eq_ite]
  by_cases h : ready x.1 x.2 = true
  · rw [approx, dite_eq_left h, ite_eq_left h]
    congr 1
    exact Nat.find_congr' (by simp [h])
  · rw [approx, dite_eq_right h, ite_eq_right h]

end SparseOrders
