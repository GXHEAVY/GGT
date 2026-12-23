/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.Instances.Int

/-!
# A constant map fails the lower distance bound

**Source.** The lower inequality in `Metric.QuasiIsometricEmbedding` forces a
uniform diameter bound on the entire preimage of any point.
-/

public section

theorem constant_on_integers_not_quasiIsometricEmbedding :
    ¬ Metric.QuasiIsometricEmbedding (fun _ : ℤ ↦ (0 : ℤ)) := by
  intro h
  obtain ⟨C, _, hc⟩ := h.nat_bounds
  have he := (hc (C + 1) 0).2
  have he' : |(C : ℝ) + 1| ≤ C := by simpa [Int.dist_eq] using he
  exact (not_le_of_gt (lt_add_one (C : ℝ))) ((le_abs_self _).trans he')
