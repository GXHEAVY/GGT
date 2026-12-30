/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.LimitRay

/-!
# Common limit classes in the intersection of two neighbourhoods

**Source.** Minasyan, [Lemma 9.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
after Swenson, finds nearby points in two quasiconvex subgroups.
Here the subsets can be disjoint and no geodesic ray is required.
-/

@[expose] public section

open Set

namespace SimpleGraph.GromovBoundary

variable {V : Type*} {D : SimpleGraph V} {S T : Set V} {o : V} {C Q R : ℕ}
    {x : D.GromovBoundary o}

theorem Represented.mono (h : x.Represented S) (hs : S ⊆ T) : x.Represented T := by
  obtain ⟨r, he, hr⟩ := h
  exact ⟨r, he, fun i ↦ hs (hr i)⟩

theorem represented_neighbourhoods_iff (c : D.Connected) (ht : D.HasThinTriangles C)
    (hs : D.IsQuasiconvex Q S) (hu : D.IsQuasiconvex R T) :
    x.Represented {z | (∃ a ∈ S, D.dist z a ≤ 2 * C + Q) ∧
      ∃ b ∈ T, D.dist z b ≤ 2 * C + R} ↔ x.Represented S ∧ x.Represented T := by
  constructor
  · intro h
    exact ⟨h.of_near c (K := 2 * C + Q) (fun _ hz ↦ by
      obtain ⟨a, ha, he⟩ := hz.1
      exact ⟨a, ha, dist_comm.trans_le he⟩),
      h.of_near c (K := 2 * C + R) (fun _ hz ↦ by
        obtain ⟨b, hb, he⟩ := hz.2
        exact ⟨b, hb, dist_comm.trans_le he⟩)⟩
  rintro ⟨h, g⟩
  obtain ⟨r, rfl, hrS⟩ := h
  have h : (mk r).Represented S := ⟨r, rfl, hrS⟩
  obtain ⟨M, hm⟩ := hs.near_at_depth c ht h
  obtain ⟨L, hl⟩ := hu.near_at_depth c ht g
  let F (n : ℕ) := M + L + n
  have aux (n : ℕ) : ∃ i ≥ n, ∃ z ∈ D.vertexInterval o (r.val i),
      D.dist o z = F n ∧ (∃ a ∈ S, D.dist z a ≤ 2 * C + Q) ∧
        ∃ b ∈ T, D.dist z b ≤ 2 * C + R := by
    obtain ⟨A, ha⟩ := hm (F n) (by unfold F; omega)
    obtain ⟨B, hb⟩ := hl (F n) (by unfold F; omega)
    obtain ⟨K, hk⟩ := r.property (F n)
    let i := n + A + B + K
    have hi : K ≤ i := by unfold i; omega
    have he := hk i hi i hi
    rw [dist_self] at he
    obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist o (r.val i)
    have hz := c.mem_vertexInterval_of_shortest hw (w.getVert_mem_support (F n))
    have hd := c.dist_getVert_of_shortest hw (show F n ≤ D.dist o (r.val i) by omega)
    exact ⟨i, by unfold i; omega, _, hz, hd, ha i (by unfold i; omega) _ hz hd,
      hb i (by unfold i; omega) _ hz hd⟩
  choose f hf t hz hd ha using aux
  have hr : D.SharesProducts o r.val (r.val ∘ f) := by
    intro k
    obtain ⟨N, hN⟩ := r.property k
    exact ⟨N, fun i hi j hj ↦ hN _ hi _ (hj.trans (hf j))⟩
  have hr' : D.IsGromovSequence o (r.val ∘ f) := hr.symm.trans hr c ht
  have he : D.SharesProducts o (r.val ∘ f) t := by
    apply hr'.shares_of_diagonal c ht
    refine fun k ↦ ⟨k + 1, fun j hj ↦ ?_⟩
    have hv := c.mem_vertexInterval.mp (hz j)
    simp only [Function.comp_apply]
    rw [dist_comm (u := r.val (f j)), hd j]
    rw [hd j] at hv
    unfold F at hv ⊢
    omega
  exact ⟨⟨_, he.symm.trans he c ht⟩, sound (hr.trans he c ht).symm, ha⟩

end SimpleGraph.GromovBoundary
