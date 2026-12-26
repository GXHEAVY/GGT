/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GroupInvariant

/-!
# Word metrics and geometric properties

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.2.5 and Definition 4.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
and [§4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=128).
-/

open Group MulAction

universe u

variable {G H : Type u} [Group G] [Group H] {ι κ X : Type*} [MetricSpace X]
  (P : Generators G ι) (S : Generators G κ) (Q : Generators H κ) [Finite ι] [Finite κ]

example {f : X → G} (h : P.QuasiIsometryFrom f) : S.QuasiIsometryFrom f :=
  (P.quasiIsometryFrom_iff S f).mp h

example {e : X ≃ G} (h : P.BilipschitzFrom e) : S.BilipschitzFrom e :=
  (P.bilipschitzFrom_iff S e).mp h

example : QuasiIsometricTo G X ↔ ∃ f : G → X, P.QuasiIsometryTo f :=
  P.quasiIsometricTo_iff

example : BilipschitzEquivalentTo G X ↔ ∃ e : G ≃ X, P.BilipschitzTo e :=
  P.bilipschitzEquivalentTo_iff

example : QuasiIsometric G H ↔ ∃ f : G → H, P.IsQuasiIsometry Q f :=
  P.quasiIsometric_iff Q

example : BilipschitzEquivalent G H ↔ ∃ e : G ≃ H, P.IsBilipschitz Q e :=
  P.bilipschitzEquivalent_iff Q

example [FG G] [FG H] (h : HasInvariantProbability G G) (k : ¬ HasInvariantProbability H H) :
    ¬ QuasiIsometric G H :=
  ((geometricProperty_iff _).mp geometricProperty_amenable).not_quasiIsometric
    (G := G) (H := H) (fun he ↦ k (he.mp h))
