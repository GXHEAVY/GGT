/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SchreierMetric

/-!
# Exact distance layers from finite neighbourhoods

**Source.** Inoue and Nakamura,
[§2.3](https://alco.centre-mersenne.org/item/10.5802/alco.367.pdf)
motivate counting by graph distance in a periodic graph. We use the unweighted
case and work with any simple graph whose neighbours can be enumerated.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Closed ball computed by one expansion of the previous ball per step. -/
def bfsBall (next : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 =>
    let b := bfsBall next x n
    b ∪ b.biUnion next

/-- The vertices first reached at time n. -/
def bfsLayer (next : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => bfsBall next x (n + 1) \ bfsBall next x n

variable {D : SimpleGraph V} {next : V → Finset V}
  (h : ∀ a b, b ∈ next a ↔ D.Adj a b) {x y : V} {n m : ℕ}

include h

theorem mem_bfsBall : y ∈ bfsBall next x n ↔ D.edist y x ≤ n := by
  induction n generalizing y with
  | zero => simp [bfsBall]
  | succ n ih =>
    rw [edist_le_succ_iff]
    simp only [bfsBall, Finset.mem_union, Finset.mem_biUnion, ih, h]

theorem mem_bfsLayer : y ∈ bfsLayer next x n ↔ D.edist y x = n := by
  cases n with
  | zero => simp [bfsLayer]
  | succ n =>
    rw [bfsLayer, Finset.mem_sdiff, mem_bfsBall h, mem_bfsBall h]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ha)
      rw [← hw, Nat.cast_le] at ha hb
      rw [← hw, Nat.cast_inj]
      omega
    · intro he
      rw [he]
      exact ⟨le_rfl, fun hle ↦ (Nat.not_succ_le_self n) (Nat.cast_le.mp hle)⟩

theorem disjoint_bfsLayer (hne : n ≠ m) :
    Disjoint (bfsLayer next x n) (bfsLayer next x m) := by
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  exact hne (Nat.cast_injective (R := ℕ∞)
    ((mem_bfsLayer h |>.mp hy).symm.trans (mem_bfsLayer h |>.mp hy')))

theorem exists_mem_bfsLayer : (∃ n, y ∈ bfsLayer next x n) ↔ D.Reachable y x := by
  constructor
  · rintro ⟨n, hn⟩
    exact reachable_of_edist_ne_top ((mem_bfsLayer h |>.mp hn) ▸ ENat.natCast_ne_top n)
  · intro hr
    exact ⟨_, (mem_bfsLayer h).mpr hr.coe_dist_eq_edist.symm⟩

end SimpleGraph
