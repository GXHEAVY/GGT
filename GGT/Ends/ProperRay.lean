/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductBoundary
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Gromov subsequences in locally finite graphs

**Sources.** Buckley and Kokkendorff,
[proofs of Theorems 2.1(b) and 2.2(b), pp. 12–14](https://mural.maynoothuniversity.ie/id/eprint/1571/1/SBFloyd.pdf#page=12),
extract Gromov subsequences and rays by compactness without hyperbolicity.
Hull, [Corollary 6.2 and Proposition 6.8](https://homepages.math.uic.edu/~mbhull/hyperbolic%20lecture%20notes.pdf#page=31),
uses compactness on bounded intervals and diagonal extraction in
proper geodesic hyperbolic spaces. We choose vertices in finite
balls. The product estimates here require no hyperbolicity.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {r : ℕ → V}

theorem IsGromovSequence.escapes (h : D.IsGromovSequence o r) (k : ℕ) :
    ∃ N, ∀ i ≥ N, k < D.dist o (r i) := by
  obtain ⟨N, hn⟩ := h k
  refine ⟨N, fun i hi ↦ ?_⟩
  have := hn i hi i hi
  rw [dist_self] at this
  omega

namespace Connected

variable [D.LocallyFinite] (c : D.Connected)
include c

private theorem choose_ray (h : ∀ i, i ≤ D.dist o (r i)) :
    ∃ s : ℕ → V, (∀ n, D.Adj (s n) (s (n + 1))) ∧ (∀ n, D.dist o (s n) = n) ∧
      ∀ n, ∃ j ≥ n, s n ∈ D.vertexInterval o (r j) := by
  classical
  choose w hw using fun i ↦ c.exists_walk_length_eq_dist o (r i)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have late (n : ℕ) : ∀ᶠ j in U.toFilter, n ≤ j :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  have aux (n : ℕ) : ∃ z : V, ∀ᶠ i in U.toFilter, (w i).getVert n = z := by
    have he : ∀ᶠ i in U.toFilter, ∃ z ∈ {z | D.dist z o ≤ n}, (w i).getVert n = z := by
      filter_upwards [late n] with i hi
      exact ⟨_, dist_comm.trans_le (c.dist_getVert_of_shortest (hw i) (hi.trans (h i))).le, rfl⟩
    obtain ⟨z, _, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (c.finite_closedBall o n)
      (P := fun z i ↦ (w i).getVert n = z)).mp he
    exact ⟨z, hz⟩
  choose s hs using aux
  refine ⟨s, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨i, hi, ha, hb⟩ := ((late (n + 1)).and ((hs n).and (hs (n + 1)))).exists
    rw [← ha, ← hb]
    exact (w i).adj_getVert_succ (by rw [hw]; exact hi.trans (h i))
  · obtain ⟨i, hi, ha⟩ := ((late n).and (hs n)).exists
    rw [← ha]
    exact c.dist_getVert_of_shortest (hw i) (hi.trans (h i))
  · obtain ⟨i, hi, ha⟩ := ((late n).and (hs n)).exists
    refine ⟨i, hi, ?_⟩
    rw [← ha]
    exact c.mem_vertexInterval_of_shortest (hw i) ((w i).getVert_mem_support _)

theorem subsequence_ray (h : ∀ k : ℕ, ∃ i, k < D.dist o (r i)) :
    ∃ (f : ℕ → ℕ) (s : ℕ → V), StrictMono f ∧
      (∀ n, D.Adj (s n) (s (n + 1))) ∧ (∀ n, D.dist o (s n) = n) ∧
      D.IsGromovSequence o (r ∘ f) ∧ D.SharesProducts o s (r ∘ f) := by
  have aux (n : ℕ) : ∃ i ≥ n, n ≤ D.dist o (r i) := by
    let a (i : ℕ) := D.dist o (r i)
    obtain ⟨i, hi⟩ := h (max n ((Finset.range n).sup a))
    refine ⟨i, ?_, (le_max_left _ _).trans hi.le⟩
    by_contra! he
    exact hi.not_ge ((Finset.le_sup (f := a) (Finset.mem_range.mpr he)).trans (le_max_right _ _))
  choose g hg he using aux
  obtain ⟨s, ha, hd, hy⟩ := c.choose_ray (r := r ∘ g) he
  choose t ht hv using hy
  obtain ⟨p, hp, hf⟩ := strictMono_subseq_of_id_le (u := g ∘ t)
    (fun i ↦ (ht i).trans (hg _))
  let f := (g ∘ t) ∘ p
  have bound (k i : ℕ) (hi : k ≤ i) :
      k + D.dist (s k) (r (f i)) ≤ D.dist o (r (f i)) := by
    have hm : s (p i) ∈ D.vertexInterval o (r (f i)) := hv _
    have hx := c.mem_vertexInterval.mp hm
    rw [hd] at hx
    have h₁ := c.dist_on_ray ha hd k (p i)
    have h₂ := c.dist_triangle (u := s k) (v := s (p i)) (w := r (f i))
    rw [min_eq_left (hi.trans (hp.id_le i))] at h₁
    omega
  refine ⟨f, s, hf, ha, hd, fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩,
    fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  · have h₁ := bound _ _ hi
    have h₂ := bound _ _ hj
    have h₃ := c.dist_triangle (u := r (f i)) (v := s (k + 1)) (w := r (f j))
    rw [dist_comm (u := r (f i)) (v := s (k + 1))] at h₃
    simp only [Function.comp_apply]
    omega
  · have h₁ := c.dist_on_ray ha hd i (k + 1)
    have h₂ := bound _ _ hj
    have h₃ := c.dist_triangle (u := s i) (v := s (k + 1)) (w := r (f j))
    simp only [Function.comp_apply, hd]
    omega

end Connected

theorem GromovBoundary.exists_ray_of_locallyFinite [D.LocallyFinite] (c : D.Connected)
    (x : D.GromovBoundary o) :
    ∃ s : D.GromovSeq o, GromovBoundary.mk s = x ∧
      (∀ n, D.Adj (s.val n) (s.val (n + 1))) ∧ ∀ n, D.dist o (s.val n) = n := by
  induction x using Quot.inductionOn with
  | h r =>
    have hu (k : ℕ) : ∃ i, k < D.dist o (r.val i) := by
      obtain ⟨N, hN⟩ := r.property.escapes k
      exact ⟨N, hN N le_rfl⟩
    obtain ⟨f, s, hf, ha, hd, hr, hs⟩ := c.subsequence_ray hu
    have hm : D.SharesProducts o r.val (r.val ∘ f) := by
      intro k
      obtain ⟨N, hN⟩ := r.property k
      exact ⟨N, fun i hi j hj ↦ hN _ hi _ (hj.trans (hf.id_le j))⟩
    exact ⟨⟨s, IsGromovSequence.of_ray c ha hd⟩,
      Eq.trans (b := GromovBoundary.mk ⟨_, hr⟩)
        (GromovBoundary.sound hs) (GromovBoundary.sound hm.symm), ha, hd⟩

end SimpleGraph
