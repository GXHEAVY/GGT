/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RipsChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing uniform steps

**Source.** Druţu and Kapovich,
[Definition 9.29(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318).
Our squares example tests the requirement of one bound for all pairs.
-/

public section

namespace RipsChainsTest

open Metric

example {X : Type*} [PseudoMetricSpace X] [IsEmpty X] : ¬ CoarselyConnected X := by
  rintro ⟨_, _, h⟩
  exact not_nonempty_iff.mpr inferInstance h.nonempty

example {X : Type*} [PseudoMetricSpace X] {r : ℝ} (h : (proximityGraph X r).Connected)
    (x y : X) : (proximityGraph X 0).Reachable x x :=
  proximityGraph.reachable_image (f := fun _ ↦ x) (fun _ _ _ ↦ (dist_self x).le) (h x y)

example {V : Type*} {D : SimpleGraph V} (c : D.Connected) :
    let := c.vertexMetric
    CoarselyConnected V := by
  let := c.vertexMetric
  refine ⟨(1 : ℕ), by simp, ?_⟩
  rw [c.proximityGraph_eq_stepGraph]
  exact c.mono (D.le_stepGraph Nat.one_pos)

example {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : QuasiIsometry f) [Nonempty X] {c b : ℝ} (h : QuasiGeodesicSpace X c b) :
    CoarselyConnected Y :=
  hf.coarselyConnected_iff.mp h.coarselyConnected

abbrev Squares := Set.range (fun n : ℕ ↦ (n : ℝ) ^ 2)

noncomputable def sqPoint (n : ℕ) : Squares := ⟨(n : ℝ) ^ 2, n, rfl⟩

theorem not_connected_squares : ¬ CoarselyConnected Squares := by
  rintro ⟨r, _, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have bound (y : Squares) (hy : (proximityGraph Squares r).Reachable (sqPoint n) y) :
      y.val ≤ (n : ℝ) ^ 2 := by
    rw [proximityGraph.reachable_iff] at hy
    induction hy with
    | refl => exact le_rfl
    | @tail a b _ hab ih =>
      obtain ⟨m, hm⟩ := b.property
      change (m : ℝ) ^ 2 = b.val at hm
      rcases le_or_gt m n with hmn | hnm
      · rw [← hm]
        exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hmn) _
      · have hs : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
        have hd : dist (a.val) (b.val) ≤ r := hab
        rw [dist_comm, Real.dist_eq] at hd
        have hl := pow_le_pow_left₀ (by positivity) hs 2
        nlinarith [(le_abs_self _).trans hd]
  have hi := bound _ (h (sqPoint n) (sqPoint (n + 1)))
  simp only [sqPoint, Nat.cast_add, Nat.cast_one] at hi
  nlinarith

end RipsChainsTest
