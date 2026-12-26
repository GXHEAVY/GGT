/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.GroupTheory.CoprodI

/-!
# Ping-pong with powers

**Source.** Löh, *Geometric Group Theory*,
[Theorem 3.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=81)
uses two domains with the second not contained in the first. Here we require
pairwise disjoint domains, allow any number of generators greater than one
and conclude injectivity without assuming generation of the ambient group.
We specialise Mathlib's free product criterion to infinite cyclic factors.
-/

@[expose] public section

open Cardinal
open scoped Pointwise Function

namespace FreeGroup

/-- Nonzero powers send the other domains into the generator's own domain. -/
theorem injective_lift_of_ping_pong_zpow {ι G X : Type*} [Nontrivial ι] [Group G]
    [MulAction G X] (a : ι → G) (D : ι → Set X) (hne : ∀ i, (D i).Nonempty)
    (hd : Pairwise (Disjoint on D))
    (h : Pairwise fun i j ↦ ∀ n : ℤ, n ≠ 0 → a i ^ n • D j ⊆ D i) :
    Function.Injective (lift a) := by
  let f (i : ι) : FreeGroup Unit →* G := lift fun _ ↦ a i
  have he : lift a = (Monoid.CoprodI.lift f).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext
    simp [f]
  rw [he, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ freeGroupEquivCoprodI.injective
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ D hne hd
  · intro i j hij
    refine freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hn
    change f i (of () ^ n) • D j ⊆ D i
    rw [map_zpow]
    simp only [f, lift_apply_of]
    apply h hij n
    rintro rfl
    exact hn (by simp [freeGroupUnitEquivInt])
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    right
    use i
    rw [freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact natCast_le_aleph0

end FreeGroup
