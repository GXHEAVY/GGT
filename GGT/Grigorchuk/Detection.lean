/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.WordProblem

/-!
# Detecting short words on finite levels

**Source.** Lysenok, Myasnikov and Ushakov,
[Lemma 2.2 and Proposition 2.5](https://arxiv.org/pdf/0808.2502#page=5).
We bound sections for either root permutation, then use the action of
the five nucleus elements on level three to test triviality.
-/

public section

namespace Grigorchuk

open InfiniteBinaryTree InfiniteBinaryTree.TreeAut

theorem weight_cons_le {x : Letter} {w : Word} (hw : Reduced (x :: w)) :
    2 * weight (x :: w) ≤ (x :: w).length + if x.isA then 0 else 1 := by
  induction w generalizing x with
  | nil => cases x <;> decide
  | cons y w ih =>
    change x.isA ≠ y.isA ∧ Reduced (y :: w) at hw
    have h := ih hw.2
    rw [weight, List.length_cons]
    split_ifs at h ⊢ <;> simp_all
    omega

theorem weight_le_half {w : Word} (hw : Reduced w) : 2 * weight w ≤ w.length + 1 := by
  cases w with
  | nil => decide
  | cons x w =>
    have h := weight_cons_le hw
    split at h <;> omega

/-- A word of length at most 2r gives sections of length at most r. -/
theorem restrict_eval {r : ℕ} {w : Word} (hw : w.length ≤ 2 * r) (i : Fin 2) :
    ∃ u : Word, u.length ≤ r ∧ eval u = restrict (eval w) i := by
  have ha := weight_le_half (reduced_reduce w)
  have hb := length_reduce_le w
  have hc := length_sections_le (reduce w)
  rw [← eval_reduce w, eval_sections]
  cases (sections (reduce w)).1
  · rw [rootSwap, Bool.cond_false, mul_one]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [restrict_phi_zero]
      exact ⟨_, by omega, rfl⟩
    · rw [restrict_phi_one]
      exact ⟨_, by omega, rfl⟩
  · rw [rootSwap, Bool.cond_true]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [restrict_phi_mul_swapRoot_zero]
      exact ⟨_, by omega, rfl⟩
    · rw [restrict_phi_mul_swapRoot_one]
      exact ⟨_, by omega, rfl⟩

theorem sectionAt_eval {r : ℕ} (v : InfiniteBinaryTree) {w : Word}
    (hw : w.length ≤ 2 ^ v.length * r) :
    ∃ u : Word, u.length ≤ r ∧ eval u = sectionAt (eval w) v := by
  induction v generalizing w with
  | nil => exact ⟨w, by simpa using hw, rfl⟩
  | cons i v ih =>
    rw [List.length_cons, pow_succ', Nat.mul_assoc] at hw
    obtain ⟨t, ht, he⟩ := restrict_eval hw i
    rw [sectionAt, ← he]
    exact ih ht

theorem sectionAt_mem_G {f : TreeAut} (hf : f ∈ G) (v : InfiniteBinaryTree) :
    sectionAt f v ∈ G := by
  obtain ⟨w, rfl⟩ := mem_G_iff.mp hf
  obtain ⟨u, _, hu⟩ := sectionAt_eval (r := w.length) v
    (w := w) (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  exact mem_G_iff.mpr ⟨u, hu⟩

theorem nucleusAt_of_length {k : ℕ} {w : Word} (hw : w.length ≤ 2 ^ k) :
    NucleusAt k (eval w) := by
  refine nucleusAt_iff.mpr fun v hv ↦ ?_
  obtain ⟨u, hu, he⟩ := sectionAt_eval (w := w) (r := 1) v (by simpa [hv] using hw)
  rw [← he]
  rcases u with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp [nucleus]
  · cases x <;> simp [Letter.toAut, nucleus]
  · simp at hu

theorem restrict_mem_stabilizerLevel {n : ℕ} {f : TreeAut}
    (hf : f ∈ stabilizerLevel (n + 1)) (i : Fin 2) :
    restrict f i ∈ stabilizerLevel n := by
  intro v hv
  have he := hf (i :: v) (by simp [hv])
  rw [apply_cons] at he
  exact (List.cons_eq_cons.mp he).2

theorem eq_one_of_mem_nucleus {f : TreeAut} (hf : f ∈ nucleus)
    (h : f ∈ stabilizerLevel 3) : f = 1 := by
  simp only [nucleus, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  have hn : a ∉ stabilizerLevel 2 := fun he ↦
    a_notMem_stabilizerLevel_one (fun v hv ↦ apply_eq_of_mem_stabilizerLevel he (by omega))
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (a_notMem_stabilizerLevel_one
      (fun v hv ↦ apply_eq_of_mem_stabilizerLevel h (by omega))).elim
  · exact (hn (restrict_b_zero ▸ restrict_mem_stabilizerLevel h 0)).elim
  · exact (hn (restrict_c_zero ▸ restrict_mem_stabilizerLevel h 0)).elim
  · have hb : b ∈ stabilizerLevel 2 := restrict_d_one ▸ restrict_mem_stabilizerLevel h 1
    exact (a_notMem_stabilizerLevel_one
      (restrict_b_zero ▸ restrict_mem_stabilizerLevel hb 0)).elim

theorem NucleusAt.eq_one {k : ℕ} {f : TreeAut} (hf : NucleusAt k f)
    (h : f ∈ stabilizerLevel (k + 3)) : f = 1 := by
  induction k generalizing f with
  | zero => exact eq_one_of_mem_nucleus hf h
  | succ k ih =>
    have h₁ : f ∈ stabilizerLevel 1 := fun v hv ↦
      apply_eq_of_mem_stabilizerLevel h (by omega)
    apply TreeAut.ext
    intro v
    cases v with
    | nil => exact map_root f
    | cons i v =>
      rw [apply_cons_of_mem_stabilizerLevel_one h₁]
      have hi : NucleusAt k (restrict f i) := by
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact hf.1
        · exact hf.2
      rw [ih hi (restrict_mem_stabilizerLevel h i)]
      rfl

theorem eval_eq_one_iff_level {k : ℕ} {w : Word} (hw : w.length ≤ 2 ^ k) :
    eval w = 1 ↔ eval w ∈ stabilizerLevel (k + 3) :=
  ⟨fun he ↦ he.symm ▸ Subgroup.one_mem _, (nucleusAt_of_length hw).eq_one⟩

end Grigorchuk
