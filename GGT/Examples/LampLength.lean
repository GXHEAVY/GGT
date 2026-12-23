/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampMoves

/-!
# Exact length in the two-state lamplighter group

**Source.** Cleary and Taback, *Dead end words in lamplighter groups and
other wreath products*, [Proposition 3.2](https://arxiv.org/pdf/math/0309344#page=5).
Include the final cursor and zero among the sites whose extremes are taken.
This writes both orders of visiting the extremes as a single expression.
-/

@[expose] public section

namespace Lamplighter

open Multiplicative

/-- The sites that every path from the identity must visit. -/
def required (s : Finset ℤ) (p : ℤ) := insert 0 (insert p s)

theorem required_nonempty (s : Finset ℤ) (p : ℤ) : (required s p).Nonempty :=
  ⟨0, Finset.mem_insert_self _ _⟩

/-- Switch count plus twice the length of the span, less the final displacement. -/
def cost (s : Finset ℤ) (p : ℤ) : ℕ :=
  let lo := (required s p).min' (required_nonempty s p)
  let hi := (required s p).max' (required_nonempty s p)
  ((s.card : ℤ) + 2 * (hi - lo) - |p|).toNat

private def fits (x : L) (a b : ℤ) : Prop :=
  a ≤ 0 ∧ 0 ≤ b ∧ a ≤ cursor x ∧ cursor x ≤ b ∧ ∀ i ∈ lit x, a ≤ i ∧ i ≤ b

private def budget (x : L) (n : ℕ) : Prop :=
  ∃ a b, fits x a b ∧ ((lit x).card : ℤ) + 2 * (b - a) ≤ (n : ℤ) + |cursor x|

private theorem budget_toggle {x : L} {n : ℕ} (h : budget x n) : budget (toggle x) (n + 1) := by
  obtain ⟨a, b, ⟨ha, hb, hl, hr, hs⟩, hc⟩ := h
  have sub : lit (toggle x) ⊆ insert (cursor x) (lit x) := by
    intro i hi
    rw [mem_lit_toggle] at hi
    rw [Finset.mem_insert]
    split at hi <;> tauto
  refine ⟨a, b, ⟨ha, hb, by simpa, by simpa, ?_⟩, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp (sub hi) with he | he
    · exact he.symm ▸ ⟨hl, hr⟩
    exact hs i he
  · have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [cursor_toggle]
    omega

private theorem budget_shift {x : L} {n : ℕ} (h : budget x n) {k : ℤ} (hk : |k| ≤ 1) :
    budget (shift x k) (n + 1) := by
  obtain ⟨a, b, ⟨ha, hb, hl, hr, hs⟩, hc⟩ := h
  let p := cursor x + k
  refine ⟨min a p, max b p, ?_, ?_⟩
  · simp only [fits, lit_shift, cursor_shift]
    exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_left _ _), min_le_right _ _,
      le_max_right _ _, fun i hi ↦ ⟨(min_le_left _ _).trans (hs i hi).1,
        (hs i hi).2.trans (le_max_left _ _)⟩⟩
  · rw [lit_shift, cursor_shift]
    unfold p
    simp only [abs_eq_max_neg] at hk hc ⊢
    omega

private theorem word_budget (w : List ((Unit ⊕ Unit) × Bool)) :
    budget (generators.wordProd w) w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [Group.Generators.wordProd_nil]
    exact ⟨0, 0, by simp [fits], by simp⟩
  | append_singleton w i ih =>
    rw [List.length_append, List.length_singleton, Group.Generators.wordProd_append]
    rcases i with ⟨(⟨⟩ | ⟨⟩), s⟩
    · let d := RestrictedWreath.lamp Lamp Line 1 (ofAdd 1)
      have hi : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by
        rw [← pow_two]; exact square_of_position_one (by rfl))
      have he : generators.wordProd [(Sum.inl (), s)] = d := by
        rw [Group.Generators.wordProd_singleton]
        cases s
        · exact hi
        · rfl
      rw [he]
      exact budget_toggle ih
    · rw [Group.Generators.wordProd_singleton]
      cases s
      · have he : (generators.val (Sum.inr ()))⁻¹ =
            RestrictedWreath.move Lamp Line (ofAdd (-1)) := by
          rw [ofAdd_neg, map_inv]
          rfl
        rw [he]
        exact budget_shift ih (by decide)
      · exact budget_shift ih (k := 1) (by decide)

private theorem clear_current (x : L) :
    ∃ y, cursor y = cursor x ∧ lit y = (lit x).erase (cursor x) ∧
      generators.wordLength x + (lit y).card ≤ generators.wordLength y + (lit x).card := by
  by_cases hx : cursor x ∈ lit x
  · refine ⟨toggle x, cursor_toggle x, toggle_lit x hx, ?_⟩
    have ht := length_toggle (toggle x)
    rw [toggle_twice] at ht
    rw [toggle_lit x hx]
    have := Finset.card_erase_add_one hx
    omega
  · exact ⟨x, rfl, (Finset.erase_eq_of_notMem hx).symm, le_rfl⟩

private theorem undo_shift (x : L) (k : ℤ) :
    generators.wordLength x ≤ generators.wordLength (shift x k) + k.natAbs := by
  simpa only [shift_back, Int.natAbs_neg] using length_shift (shift x k) (-k)

/-- Starting from one end of the interval, clear all lamps on the way to
the other end q, then return to zero. -/
private theorem sweep (q : ℤ) (x : L)
    (hs : ∀ i ∈ lit x, min (cursor x) q ≤ i ∧ i ≤ max (cursor x) q) :
    generators.wordLength x ≤ (lit x).card + (cursor x - q).natAbs + q.natAbs := by
  suffices ∀ n : ℕ, ∀ u : L, (cursor u - q).natAbs = n →
      (∀ i ∈ lit u, min (cursor u) q ≤ i ∧ i ≤ max (cursor u) q) →
      generators.wordLength u ≤ (lit u).card + n + q.natAbs from this _ x rfl hs
  intro n
  induction n with
  | zero =>
    intro u hu h
    obtain ⟨v, hv, he, hl⟩ := clear_current u
    have hem : lit v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      rw [he, Finset.mem_erase] at hi
      have hh := h i hi.2
      omega
    have := length_of_unlit v hem
    omega
  | succ n ih =>
    intro u hu h
    obtain ⟨v, hv, he, hl⟩ := clear_current u
    let k : ℤ := if cursor u < q then 1 else -1
    have hk : k = 1 ∧ cursor u < q ∨ k = -1 ∧ q < cursor u := by
      unfold k
      split <;> omega
    have hm : (cursor (shift v k) - q).natAbs = n := by rw [cursor_shift]; omega
    have hs' (i : ℤ) (hi : i ∈ lit (shift v k)) :
        min (cursor (shift v k)) q ≤ i ∧ i ≤ max (cursor (shift v k)) q := by
      rw [lit_shift, he, Finset.mem_erase] at hi
      rw [cursor_shift]
      have hh := h i hi.2
      omega
    have h₁ := ih _ hm hs'
    rw [lit_shift] at h₁
    have h₂ := undo_shift v k
    omega

private theorem length_of_fits {x : L} {a b : ℤ} (hf : fits x a b) :
    (generators.wordLength x : ℤ) + |cursor x| ≤ (lit x).card + 2 * (b - a) := by
  obtain ⟨ha, hb, hl, hr, hs⟩ := hf
  have aux (p q : ℤ) (hp : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
      generators.wordLength x ≤ (lit x).card + (p - q).natAbs + q.natAbs +
        (p - cursor x).natAbs := by
    have he : cursor (shift x (p - cursor x)) = p := by rw [cursor_shift]; omega
    apply (undo_shift x (p - cursor x)).trans
    apply Nat.add_le_add_right
    have h := sweep q (shift x (p - cursor x))
    rw [he, lit_shift] at h
    exact h fun i hi ↦ by have := hs i hi; omega
  have h₁ := aux a b (.inl ⟨rfl, rfl⟩)
  have h₂ := aux b a (.inr ⟨rfl, rfl⟩)
  rw [abs_eq_max_neg]
  omega

private theorem fits_iff (x : L) (a b : ℤ) :
    fits x a b ↔ ∀ i ∈ required (lit x) (cursor x), a ≤ i ∧ i ≤ b := by
  simp only [fits, required, Finset.forall_mem_insert]
  tauto

/-- Any interval containing the required sites with both endpoints required
gives an equality in integers, before taking the natural-number cost. -/
theorem length_eq_of_extremes (x : L) (a b : ℤ)
    (ha : a ∈ required (lit x) (cursor x)) (hb : b ∈ required (lit x) (cursor x))
    (h : ∀ i ∈ required (lit x) (cursor x), a ≤ i ∧ i ≤ b) :
    (generators.wordLength x : ℤ) + |cursor x| = (lit x).card + 2 * (b - a) := by
  apply le_antisymm (length_of_fits ((fits_iff x a b).mpr h))
  obtain ⟨w, hw, he⟩ := (generators.wordLength_le_iff x).mp le_rfl
  have hp := word_budget w
  rw [he] at hp
  obtain ⟨l, r, hf, hn⟩ := hp
  have hl := ((fits_iff x l r).mp hf a ha).1
  have hr := ((fits_iff x l r).mp hf b hb).2
  omega

/-- Any enclosing interval gives an upper bound. -/
theorem length_le_of_bounds (x : L) (a b : ℤ)
    (h : ∀ i ∈ required (lit x) (cursor x), a ≤ i ∧ i ≤ b) :
    (generators.wordLength x : ℤ) + |cursor x| ≤ (lit x).card + 2 * (b - a) :=
  length_of_fits ((fits_iff x a b).mpr h)

/-- Choose a shortest enclosing interval and expose the length identity. -/
theorem exists_extremes (x : L) :
    ∃ a b : ℤ, a ≤ 0 ∧ 0 ≤ b ∧ a ≤ cursor x ∧ cursor x ≤ b ∧
      (∀ i ∈ lit x, a ≤ i ∧ i ≤ b) ∧
      (generators.wordLength x : ℤ) + |cursor x| = (lit x).card + 2 * (b - a) := by
  let t := required (lit x) (cursor x)
  have ht : t.Nonempty := required_nonempty _ _
  have h : ∀ i ∈ t, t.min' ht ≤ i ∧ i ≤ t.max' ht :=
    fun i hi ↦ ⟨t.min'_le i hi, t.le_max' i hi⟩
  obtain ⟨ha, hb, hl, hr, hs⟩ := (fits_iff x _ _).mpr h
  exact ⟨_, _, ha, hb, hl, hr, hs, length_eq_of_extremes x _ _ (t.min'_mem ht)
    (t.max'_mem ht) h⟩

/-- The length depends only on the lit sites and the final position. -/
theorem wordLength_eq (x : L) : generators.wordLength x = cost (lit x) (cursor x) := by
  let t := required (lit x) (cursor x)
  have ht : t.Nonempty := required_nonempty _ _
  have h := length_eq_of_extremes x _ _ (t.min'_mem ht) (t.max'_mem ht)
    (fun i hi ↦ ⟨t.min'_le i hi, t.le_max' i hi⟩)
  unfold cost
  dsimp only
  unfold t at h
  omega

end Lamplighter
