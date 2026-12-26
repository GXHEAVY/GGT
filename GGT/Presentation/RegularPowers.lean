/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.StablePowers
public import Mathlib.Computability.DFA

/-!
# A period bound for regular geodesic languages

**Source.** Hermiller, Holt and Rees,
[§1](https://www.math.unl.edu/~shermiller2/webppr/starfreegeodesic.pdf#page=1),
study regularity of the set of all geodesics. We apply the finite-state
argument of Mathlib's `DFA.pumping_lemma` at period boundaries.
-/

@[expose] public section

namespace DFA

variable {α σ : Type*} [Fintype σ] (M : DFA α σ)

/-- Each state reached at a period boundary already occurs among the first
`card σ` boundaries, starting with the empty prefix. -/
theorem eval_repeatedWord (w : List α) (n : ℕ) :
    ∃ i < Fintype.card σ, M.eval (List.replicate n w).flatten =
      M.eval (List.replicate i w).flatten := by
  let run (n : ℕ) := M.eval (List.replicate n w).flatten
  have he : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card σ ∧ run i = run j := by
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card σ + 1) ↦ run i) (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, Nat.le_of_lt_succ b.isLt, hab⟩
    · exact ⟨b, a, h, Nat.le_of_lt_succ a.isLt, hab.symm⟩
  obtain ⟨i, j, hij, hj, he⟩ := he
  have hrun (a b : ℕ) : run (a + b) = M.evalFrom (run a) (List.replicate b w).flatten := by
    unfold run
    rw [List.replicate_add, List.flatten_append, eval, evalFrom_of_append]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < Fintype.card σ
    · exact ⟨n, hn, rfl⟩
    obtain ⟨r, hr, h⟩ := ih (i + (n - j)) (by omega)
    refine ⟨r, hr, Eq.trans ?_ h⟩
    change run n = run (i + (n - j))
    rw [hrun, he, ← hrun, Nat.add_sub_of_le (by omega : j ≤ n)]

end DFA

namespace Group.Generators

variable {G ι σ : Type*} [Group G] (P : Generators G ι)

/-- All shortest signed words in the fixed generating family. -/
def geodesicLanguage : Language (ι × Bool) := {w | P.IsGeodesic w}

/-- For an automaton recognising all geodesics, a shortest power whose exponent
is the number of states certifies every power. -/
theorem all_powers_of_dfa [Fintype σ] (M : DFA (ι × Bool) σ)
    (hM : M.accepts = P.geodesicLanguage) {w : List (ι × Bool)}
    (hw : P.IsGeodesic (List.replicate (Fintype.card σ) w).flatten) (m : ℕ) :
    P.IsGeodesic (List.replicate m w).flatten := by
  obtain ⟨i, hi, he⟩ := M.eval_repeatedWord w m
  have hp : P.IsGeodesic (List.replicate i w).flatten := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi.le
    rw [hk, List.replicate_add, List.flatten_append] at hw
    simpa using hw.take (List.replicate i w).flatten.length
  change (List.replicate m w).flatten ∈ P.geodesicLanguage
  rw [← hM, M.mem_accepts, he, ← M.mem_accepts, hM]
  exact hp

/-- Regularity gives a uniform bound in whole periods on how far to test. -/
theorem exists_period_bound_of_regular (h : P.geodesicLanguage.IsRegular) :
    ∃ n : ℕ, ∀ w : List (ι × Bool), P.HasLocalPowers (n * w.length) w →
      ∀ m, P.IsGeodesic (List.replicate m w).flatten := by
  obtain ⟨σ, hσ, M, hM⟩ := h
  refine ⟨Fintype.card σ, fun w hw ↦ P.all_powers_of_dfa M hM ?_⟩
  let n := Fintype.card σ
  have hu := hw n 0 (n * w.length) (Nat.zero_le _) le_rfl (by rw [Nat.sub_zero])
  simpa only [IsGeodesic, List.drop_zero, Nat.sub_zero, ← w.length_repeatedWord n,
    List.take_length] using hu

end Group.Generators
