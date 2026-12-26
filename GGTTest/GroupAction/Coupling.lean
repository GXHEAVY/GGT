/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.DynamicCriterion
public import GGT.Metric.Commensurability

/-!
# Using the dynamic criterion

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=124).
We test both implications and allow a coupling space in an arbitrary universe.
-/

open Group MulAction

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H] [FG G] [FG H]

example : HasTopologicalCoupling.{u, v, max u v} G H ↔ QuasiIsometric G H :=
  (dynamic_criterion (G := G) (H := H)).out 1 3

example : HasSetCoupling.{u, v, max u v} G H ↔ QuasiIsometric G H :=
  (dynamic_criterion (G := G) (H := H)).out 2 3

example (N : Subgroup G) [N.Normal] [Finite N] :
    HasTopologicalCoupling.{u, u, u} G (G ⧸ N) :=
  (QuasiIsometric.of_finite_quotient N).topologicalCoupling

omit [FG G] [FG H] in
example {X : Type*} [TopologicalSpace X] [MulAction G X] [MulAction H X]
    (h : TopologicalCoupling G H X) {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Generators G ι) (Q : Generators H κ) : ∃ f, P.IsQuasiIsometry Q f :=
  h.setCoupling.exists_quasiIsometry P Q

example : HasSetCoupling.{u, u, u} G G :=
  (QuasiIsometric.refl G).topologicalCoupling.toSet
