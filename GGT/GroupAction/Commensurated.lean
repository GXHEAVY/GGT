/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.GraphOrbit
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Commensurated vertex stabilisers

**Source.** Le Boudec and Wesolek,
[Introduction, p. 3](https://adrienleboudec.perso.math.cnrs.fr/commens.aaut.pdf#page=3).
Every suborbit is contained in a finite sphere. This argument does not
require vertex transitivity.
-/

public section

namespace SimpleGraph.InvariantUnder

open Subgroup MulAction

variable {G V : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
    [D.LocallyFinite] (ha : D.InvariantUnder G) (c : D.Connected)

include ha c

theorem finite_stabilizer_orbit (x y : V) : (orbit (stabilizer G x) y).Finite := by
  apply (c.finite_closedBall x (D.dist y x)).subset
  rintro _ ⟨g, rfl⟩
  have he := ha.dist_smul g.val y x
  rw [mem_stabilizer_iff.mp g.property] at he
  exact he.le

theorem finite_relIndex_stabilizer (x y : V) :
    (stabilizer G y).IsFiniteRelIndex (stabilizer G x) := by
  rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
  have hs : (stabilizer G y).subgroupOf (stabilizer G x) = stabilizer (stabilizer G x) y := by
    ext
    rfl
  rw [hs]
  have := (ha.finite_stabilizer_orbit c x y).to_subtype
  exact Finite.of_equiv _ (orbitEquivQuotientStabilizer (stabilizer G x) y)

theorem commensurable_stabilizer (x y : V) :
    (stabilizer G x).Commensurable (stabilizer G y) :=
  ⟨ha.finite_relIndex_stabilizer c y x, ha.finite_relIndex_stabilizer c x y⟩

theorem commensurator_stabilizer (x : V) :
    Commensurable.commensurator (stabilizer G x) = ⊤ := by
  apply top_unique
  intro g _
  rw [Commensurable.commensurator_mem_iff]
  have h := ha.commensurable_stabilizer c (g • x) x
  rw [stabilizer_smul_eq_stabilizer_map_conj] at h
  exact h

end SimpleGraph.InvariantUnder
