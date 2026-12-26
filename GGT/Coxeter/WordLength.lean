/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Geometry.Group.WordMetric

/-!
# Coxeter length as word length

**Sources.** Mathlib's
[Coxeter length](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Length.lean)
and [word metric](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Group/WordMetric.lean)
minimise over unsigned and signed words respectively. We compare them by
forgetting the signs of the simple reflections.
-/

@[expose] public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A Coxeter system's simple reflections as a generating family. -/
def generators : Group.Generators W B :=
  ⟨cs.simple, cs.subgroupClosure_range_simple⟩

theorem generators_wordProd (l : List (B × Bool)) :
    cs.generators.wordProd l = cs.wordProd (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    rw [Group.Generators.wordProd_cons, ih]
    cases b <;> simp [wordProd_cons, generators, inv_simple]

theorem generators_wordLength (w : W) :
    cs.generators.wordLength w = cs.length w := by
  apply Nat.le_antisymm
  · obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
    have h := cs.generators.wordLength_wordProd_le (l.map fun i ↦ (i, true))
    rw [cs.generators_wordProd] at h
    simpa [List.map_map, Function.comp_def, hl.eq] using h
  · obtain ⟨l, hl, rfl⟩ := cs.generators.exists_isGeodesic w
    rw [hl.eq, cs.generators_wordProd]
    simpa using cs.length_wordProd_le (l.map Prod.fst)

theorem generators_isGeodesic_iff (l : List (B × Bool)) :
    cs.generators.IsGeodesic l ↔ cs.IsReduced (l.map Prod.fst) := by
  simp [Group.Generators.IsGeodesic, IsReduced, cs.generators_wordLength, cs.generators_wordProd]

end CoxeterSystem
