/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.RestrictedWreath
public import GGT.Growth.WordSphere
public import GGT.Growth.ChangeGenerators

/-!
# Exponential growth along a path of lamp sites

**Source.** [*Amenability 2*, Exercise 0.2(b)](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1).
The path argument works for every infinite finitely generated position group.
At each of n distinct sites one may switch or leave the lamp alone.
-/

public section

namespace RestrictedWreath

open Set Group

variable {D Q ι κ : Type*} [Group D] [Group Q]
  (A : Generators D ι) (B : Generators Q κ)

theorem length_move (q : Q) :
    (generators A B).wordLength (move D Q q) ≤ B.wordLength q := by
  have h (j : κ) : (generators A B).wordLength (move D Q (B.val j)) ≤ 1 := by
    simpa [generators] using (generators A B).wordLength_wordProd_le [(Sum.inr j, true)]
  simpa using B.wordLength_map_le (generators A B) (move D Q) h q

theorem length_lamp (d : D) :
    (generators A B).wordLength (lamp D Q 1 d) ≤ A.wordLength d := by
  have h (i : ι) : (generators A B).wordLength (lamp D Q 1 (A.val i)) ≤ 1 := by
    simpa [generators] using (generators A B).wordLength_wordProd_le [(Sum.inl i, true)]
  simpa using A.wordLength_map_le (generators A B) (lamp D Q 1) h d

private theorem lamp_step (x : RestrictedWreath D Q) (d : D) (q j : Q) :
    letI := Classical.decEq Q
    (x * lamp D Q 1 d * move D Q q).val.left j =
      x.val.left j * (if j = x.val.right then d else 1) := by
  classical
  simp [inv_mul_eq_one, eq_comm]

private theorem configurations {d : D} (hd : d ≠ 1) (hl : A.wordLength d ≤ 1)
    (n : ℕ) (q : Q) (hq : B.wordLength q = n) :
    ∃ s : Set (RestrictedWreath D Q), s.Finite ∧ s.ncard = 2 ^ n ∧
      ∀ x ∈ s, x.val.right = q ∧ (generators A B).wordLength x ≤ 2 * n ∧
        ∀ j, n ≤ B.wordLength j → x.val.left j = 1 := by
  classical
  induction n generalizing q with
  | zero =>
    have he : q = 1 := B.wordLength_eq_zero_iff.mp hq
    exact ⟨{1}, finite_singleton _, by simp, by simp [he]⟩
  | succ n ih =>
    obtain ⟨p, b, hp, hb, rfl⟩ := B.split_wordLength hq
    obtain ⟨s, hs, hn, hx⟩ := ih p hp
    let f := fun (e : D) (x : RestrictedWreath D Q) ↦ x * lamp D Q 1 e * move D Q b
    have hi (e : D) : Function.Injective (f e) :=
      fun _ _ he ↦ mul_right_cancel (mul_right_cancel he)
    have read (e : D) (x : RestrictedWreath D Q) (h : x ∈ s) : (f e x).val.left p = e := by
      obtain ⟨hr, _, hu⟩ := hx x h
      simp only [f, lamp_step, hr, hu p hp.ge, ite_true, one_mul]
    have dis : Disjoint (f 1 '' s) (f d '' s) := by
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      exact hd ((read d y hy).symm.trans ((congrArg
        (fun z : RestrictedWreath D Q ↦ z.val.left p) he).trans (read 1 x hx)))
    refine ⟨_, (hs.image (f 1)).union (hs.image (f d)), ?_, ?_⟩
    · rw [ncard_union_eq dis (hs.image _) (hs.image _), ncard_image_of_injective _ (hi 1),
        ncard_image_of_injective _ (hi d), hn, pow_succ, mul_two]
    · intro y hy
      obtain ⟨e, he, x, hxs, rfl⟩ :
          ∃ e, A.wordLength e ≤ 1 ∧ ∃ x ∈ s, f e x = y := by
        rcases hy with hy | hy
        · exact ⟨1, by simp, hy⟩
        · exact ⟨d, hl, hy⟩
      obtain ⟨hr, hlen, hu⟩ := hx x hxs
      refine ⟨by simp [f, hr], ?_, ?_⟩
      · let P := generators A B
        refine (P.wordLength_mul_le _ _).trans ?_
        have ht := (P.wordLength_mul_le x (lamp D Q 1 e)).trans
          (Nat.add_le_add hlen ((length_lamp A B e).trans he))
        have hm := (length_move A B b).trans_eq hb
        exact (Nat.add_le_add ht hm).trans (by omega)
      · intro j hj
        have hjp : j ≠ p := fun he ↦ by subst j; omega
        simp only [f, lamp_step, hr, ite_eq_right hjp, hu j (by omega), mul_one]

variable [Finite ι] [Finite κ] [Nontrivial D] [Infinite Q]

theorem pow_le_wordGrowth (n : ℕ) : 2 ^ n ≤ (generators A B).wordGrowth (2 * n) := by
  have hex : ∃ i, A.val i ≠ 1 := by
    by_contra! h
    have he : Subgroup.closure (range A.val) ≤ ⊥ := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    rw [A.closure_eq_top] at he
    exact top_ne_bot (le_bot_iff.mp he)
  obtain ⟨i, hi⟩ := hex
  have hl : A.wordLength (A.val i) ≤ 1 := by
    simpa using A.wordLength_wordProd_le [(i, true)]
  obtain ⟨q, hq⟩ := B.exists_wordLength_eq n
  obtain ⟨s, _, hn, hs⟩ := configurations A B hi hl n q hq
  exact hn.ge.trans (ncard_le_ncard (fun x hx ↦ (hs x hx).2.1)
    ((generators A B).finite_wordBall _))

include A B in
theorem not_subexponential {σ : Type*} [Finite σ]
    (P : Generators (RestrictedWreath D Q) σ) : ¬ HasSubexponentialGrowth P.wordGrowth := by
  intro hp
  have hs : HasSubexponentialGrowth (generators A B).wordGrowth :=
    (P.subexponential_wordBall_iff (generators A B)).mp hp
  obtain ⟨n, hn⟩ := (HasSubexponentialGrowth.iff_eventually_lt_pow.mp
    (hs.comp_mul (by decide : 0 < 2)) 2 (by norm_num)).exists
  exact (pow_le_wordGrowth A B n).not_gt (by exact_mod_cast hn)

end RestrictedWreath
