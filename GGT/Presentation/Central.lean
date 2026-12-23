/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Filling

/-!
# Lower bounds from a central element

**Source.** *The Dehn function of Baumslag's metabelian group*,
[§2](https://pi.math.cornell.edu/~riley/papers/Baumslag_Dehn_function/Baumslag_Dehn_function.pdf#page=3).
If each relator contributes at most one unit in a central cyclic group,
its exponent gives a lower bound for the number of conjugates.
-/

public section

namespace Group.HasAreaLE

variable {F H : Type*} [Group F] [Group H] {S : Set F} {x : F} {n : ℕ}

theorem exists_central_exponent (h : HasAreaLE S x n) (φ : F →* H) (c : H)
    (hc : ∀ a : F, Commute (φ a) c)
    (hs : ∀ r ∈ S, ∃ i : ℤ, i.natAbs ≤ 1 ∧ φ r = c ^ i) :
    ∃ i : ℤ, i.natAbs ≤ n ∧ φ x = c ^ i := by
  obtain ⟨l, hl, rfl, hw⟩ := h
  suffices ∃ i : ℤ, i.natAbs ≤ l.length ∧ φ l.prod = c ^ i by
    obtain ⟨i, hi, he⟩ := this
    exact ⟨i, hi.trans hl, he⟩
  clear hl
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨a, r, hr, rfl⟩ := hw p (by simp)
    obtain ⟨j, hj, he⟩ := ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht))
    have hr' : ∃ i : ℤ, i.natAbs ≤ 1 ∧ φ r = c ^ i := by
      rcases hr with hp | hm
      · exact hs r hp
      obtain ⟨i, hi, hf⟩ := hs r⁻¹ hm
      exact ⟨-i, by simpa, by rw [zpow_neg, ← hf, map_inv, inv_inv]⟩
    obtain ⟨i, hi, hf⟩ := hr'
    refine ⟨i + j, by rw [List.length_cons]; omega, ?_⟩
    rw [List.prod_cons, map_mul, map_mul, map_mul, map_inv, he, hf,
      ((hc a).zpow_right i).eq, mul_inv_cancel_right, zpow_add]

theorem central_lower_bound (h : HasAreaLE S x n) (φ : F →* H) (c : H)
    (hc : ∀ a : F, Commute (φ a) c)
    (hs : ∀ r ∈ S, ∃ i : ℤ, i.natAbs ≤ 1 ∧ φ r = c ^ i)
    (hi : Function.Injective fun i : ℤ ↦ c ^ i) {k : ℤ} (hx : φ x = c ^ k) :
    k.natAbs ≤ n := by
  obtain ⟨i, he, hf⟩ := h.exists_central_exponent φ c hc hs
  rwa [show k = i from hi (hx.symm.trans hf)]

end Group.HasAreaLE
