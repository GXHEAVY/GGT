/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Morse
public import GGT.Examples.Ladder
public import GGT.Examples.LineAutomorphisms

/-!
# Stability along the even integers

**Source.** Gouëzel,
[The Morse–Gromov theorem](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=68).
The chain jumps over every odd integer.
-/

open SimpleGraph PeriodicLine

public theorem PeriodicLine.even_chain (n : ℕ) :
    line.IsQuasiGeodesic 2 n (fun i ↦ (2 * i : ℤ)) := by
  have hd (x y : ℤ) : line.dist x y = (y - x).natAbs := geodesic.dist x y
  constructor
  · intro i _
    rw [hd]
    omega
  · intro i j _ _
    rw [hd]
    omega

example : ∃ M : ℕ, ∀ n : ℕ, ∀ w : line.Walk 0 (2 * n : ℤ),
    w.length = line.dist 0 (2 * n : ℤ) →
      (∀ z ∈ w.support, ∃ i ≤ n, line.dist z (2 * i : ℤ) ≤ M) ∧
      ∀ i ≤ n, ∃ z ∈ w.support, line.dist (2 * i : ℤ) z ≤ M := by
  obtain ⟨M, hM⟩ := connected.morse
    (connected.hasThinTriangles_of_bound isTree.hasGromovProductBound) 2
  refine ⟨M, fun n ↦ ?_⟩
  simpa using hM (even_chain n)
