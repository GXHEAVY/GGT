/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Detecting acyclicity by a height function

**Source.** Löh, *Geometric Group Theory*,
[Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55)
motivates this criterion, used for the free Cayley graph and the integer line.
-/

public section

open SimpleGraph

/-- A maximal vertex of a cycle would have two distinct neighbours of no greater height. -/
theorem SimpleGraph.isAcyclic_of_unique_descent {V : Type*} (D : SimpleGraph V)
    (height : V → ℕ)
    (h : ∀ x y z, D.Adj x y → D.Adj x z → height y ≤ height x → height z ≤ height x → y = z) :
    D.IsAcyclic := by
  classical
  intro x p hp
  obtain ⟨u, hu, hm⟩ := p.support.toFinset.exists_max_image height
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have hu' := List.mem_toFinset.mp hu
  let q := p.rotate u hu'
  have hq : q.IsCycle := hp.rotate hu'
  have hle (i : ℕ) : height (q.getVert i) ≤ height u :=
    hm _ (List.mem_toFinset.mpr ((p.mem_support_rotate_iff u hu').mp (q.getVert_mem_support i)))
  exact hq.snd_ne_penultimate (h u q.snd q.penultimate (Walk.adj_snd hq.not_nil)
    (Walk.adj_penultimate hq.not_nil).symm (hle 1) (hle (q.length - 1)))
