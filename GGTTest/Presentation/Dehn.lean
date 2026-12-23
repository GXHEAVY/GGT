/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.Dehn
public import GGT.FreeGroup.Hyperbolicity
public import GGT.BassSerre.Hyperbolicity
public import Mathlib.Data.ZMod.Basic

/-!
# Local shortening and presentation checks

**Sources.** Löh,
[Theorem 6.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178)
and Alonso et al.,
[Theorem 2.16](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=27).
-/

open Group FreeGroup Monoid.Coprod

example (α : Type*) : (standardGenerators α).HasShortcuts 2 := by
  apply (standardGenerators α).hasShortcuts_of_bound (δ := 0) (r := 1)
  · intro _ o x y z
    rw [sub_zero]
    exact standard_min_gromovProduct_le o x y z
  · norm_num

example : IsFinitelyPresented (Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 3)) :=
  (BassSerre.FreeProduct.wordHyperbolic _ _).isFinitelyPresented

example {ι : Type*} [Finite ι] (P : Generators (FreeGroup (Fin 2)) ι) :
    ∃ Q : Presentation (FreeGroup (Fin 2)) ι, Q.toGenerators = P ∧
      Q.rel.Finite ∧ Q.HasLinearFilling 1 :=
  (FreeGroup.wordHyperbolic _).exists_presentation P

example {G : Type*} [Group G] {S : Set G} {x y : G} (hx : x ∈ S) (hy : y ∈ S) (a b : G) :
    HasAreaLE S (a * x * a⁻¹ * (b * y * b⁻¹)) 2 :=
  (HasAreaLE.conjugate_relator hx a).mul (HasAreaLE.conjugate_relator hy b)
