/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.MedianClosure

/-!
# A round bound for finite Helly witnesses

**Sources.** Chen, Poulin, Tao and Tserunyan,
[Corollary 2.21](https://arxiv.org/pdf/2308.13010v2#page=11),
give finite Helly in median graphs. We adapt the three-block argument of
ten Cate, [proof of Proposition 3.1](https://arxiv.org/pdf/2609.08961#page=9),
using ternary medians to intersect convex sets starting from pair witnesses.
-/

@[expose] public section

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {s : Set V} {x : V}

/-- One round forms medians of triples in the preceding round, allowing repetitions. -/
def medianRound (D : SimpleGraph V) (s : Set V) : ℕ → Set V
  | 0 => s
  | k + 1 => {m | ∃ a ∈ D.medianRound s k, ∃ b ∈ D.medianRound s k, ∃ c ∈ D.medianRound s k,
    D.IsMedianVertex a b c m}

theorem medianRound_subset_closure {k : ℕ} (h : x ∈ D.medianRound s k) :
    D.MedianClosure s x := by
  induction k generalizing x with
  | zero => exact .base h
  | succ k ih =>
    obtain ⟨_, ha, _, hb, _, hc, hm⟩ := h
    exact .step (ih ha) (ih hb) (ih hc) hm

/-- Number of simultaneous requests guaranteed at depth k given all pair witnesses. -/
def medianCapacity : ℕ → ℕ
  | 0 => 2
  | k + 1 => medianCapacity k + medianCapacity k / 2

theorem le_medianCapacity (k : ℕ) : k + 2 ≤ medianCapacity k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [medianCapacity]
    omega

/-- Cover each request twice with three smaller lists. -/
theorem median_cover (F : Finset ι) {m : ℕ} (h : F.card ≤ m + m / 2) :
    ∃ A B C : Finset ι, A.card ≤ m ∧ B.card ≤ m ∧ C.card ≤ m ∧
      ∀ i, i ∈ F ↔ (i ∈ A ∧ i ∈ B) ∨ (i ∈ C ∧ i ∈ A) ∨ (i ∈ C ∧ i ∈ B) := by
  classical
  let r := F.card - m
  obtain ⟨P, hp, he⟩ := Finset.exists_subset_card_eq (show r ≤ F.card by omega)
  have hp' := Finset.card_sdiff_of_subset hp
  obtain ⟨Q, hq, hf⟩ := Finset.exists_subset_card_eq (show r ≤ (F \ P).card by omega)
  have hq' := Finset.card_sdiff_of_subset (hq.trans Finset.sdiff_subset)
  have hu := Finset.card_union_le P Q
  refine ⟨F \ P, F \ Q, P ∪ Q, by omega, by omega, by omega, fun i ↦ ?_⟩
  have hi := @hp i
  have hj := @hq i
  simp only [Finset.mem_union, Finset.mem_sdiff] at hj ⊢
  tauto

/-- Pair witnesses may be restricted to an arbitrary nonempty starting set.
Only convexity of the individual requests is needed. -/
theorem IsMedianGraph.medianRound_helly (g : D.IsMedianGraph) (hs : s.Nonempty)
    {A : ι → Set V} (hc : ∀ i, D.IsIntervalConvex (A i))
    (hp : ∀ i j, ∃ v ∈ s, v ∈ A i ∧ v ∈ A j) (k : ℕ)
    (F : Finset ι) (hF : F.card ≤ medianCapacity k) :
    ∃ v ∈ D.medianRound s k, ∀ i ∈ F, v ∈ A i := by
  classical
  induction k generalizing F with
  | zero =>
    rw [medianCapacity] at hF
    rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h | h | h
    · rw [Finset.card_eq_zero.mp h]
      exact ⟨_, hs.choose_spec, by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      obtain ⟨v, hv, ha, _⟩ := hp i i
      exact ⟨v, hv, by simp [ha]⟩
    · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp h
      obtain ⟨v, hv, ha, hb⟩ := hp i j
      exact ⟨v, hv, by simp [ha, hb]⟩
  | succ k ih =>
    rw [medianCapacity] at hF
    obtain ⟨P, Q, R, hP, hQ, hR, hcover⟩ := median_cover F hF
    obtain ⟨x, hx, hu⟩ := ih P hP
    obtain ⟨y, hy, hv⟩ := ih Q hQ
    obtain ⟨z, hz, hw⟩ := ih R hR
    obtain ⟨m, hm, _⟩ := g.median x y z
    refine ⟨m, ⟨x, hx, y, hy, z, hz, hm⟩, fun i hi ↦ ?_⟩
    rcases (hcover i).mp hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact hc i x (hu i a) y (hv i b) hm.1
    · exact hc i z (hw i a) x (hu i b) hm.2.1
    · exact hc i z (hw i a) y (hv i b) hm.2.2

end SimpleGraph
