/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.Models

/-!
# Applying the model geometry obstructions

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=120).
Check both flat obstructions and the hyperbolic obstruction on a fixed topology.
-/

open Metric Group

universe u v

variable {n : ℕ} {M : Type u}

section

variable [MetricSpace M] [CompactSpace M] (C : RiemannianCover.{u, v} n M) (b : M)

example (h : C.IsFlat) : QuasiIsometric (FundamentalGroup M b) (IntLattice.Lattice n) :=
  (C.flat_comparison h b).2

example (h : C.IsHyperbolic) :
    QuasiIsometricTo (FundamentalGroup M b) (HyperbolicSpace n) :=
  C.hyperbolic_comparison h b

end

variable [TopologicalSpace M] [CompactSpace M] (b : M)

example (h : ¬ QuasiIsometricTo (FundamentalGroup M b) (EuclideanSpace ℝ (Fin n))) :
    ¬ AdmitsFlat.{u, v} M n :=
  flat_obstruction b (Or.inl h)

example (h : ¬ QuasiIsometric (FundamentalGroup M b) (IntLattice.Lattice n)) :
    ¬ AdmitsFlat.{u, v} M n :=
  flat_obstruction b (Or.inr h)

example (h : ¬ QuasiIsometricTo (FundamentalGroup M b) (HyperbolicSpace n)) :
    ¬ AdmitsHyperbolic.{u, v} M n :=
  hyperbolic_obstruction b h
