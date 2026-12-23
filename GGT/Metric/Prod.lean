/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SchreierMetric
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Moving one coordinate at a time in a direct product

**Source.** Woess, *Random Walks on Infinite Graphs and Groups*,
[§4, preceding (4.8)](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf).
We identify the Cartesian product of Cayley graphs and deduce the length formula.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}

theorem Connected.dist_boxProd (c : D.Connected) (d : E.Connected) (x y : V × W) :
    (D □ E).dist x y = D.dist x.1 y.1 + E.dist x.2 y.2 := by
  unfold SimpleGraph.dist
  rw [edist_boxProd, ENat.toNat_add (edist_ne_top_iff_reachable.mpr (c _ _))
    (edist_ne_top_iff_reachable.mpr (d _ _))]

end SimpleGraph

namespace Group.Generators

open SimpleGraph Set

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) (Q : Generators H κ)

/-- A letter acts in precisely one of the factors. Identity letters are allowed. -/
def prod : Generators (G × H) (ι ⊕ κ) where
  val := Sum.elim ((MonoidHom.inl G H) ∘ P.val) ((MonoidHom.inr G H) ∘ Q.val)
  closure_eq_top := by
    apply top_unique
    rw [Set.Sum.elim_range, range_comp, range_comp, Subgroup.closure_union,
      ← MonoidHom.map_closure, ← MonoidHom.map_closure, P.closure_eq_top, Q.closure_eq_top,
      ← Subgroup.top_prod_top, Subgroup.prod_le_iff]
    exact ⟨le_sup_left, le_sup_right⟩

theorem mulCayley_prod :
    mulCayley (range (P.prod Q).val) = mulCayley (range P.val) □ mulCayley (range Q.val) := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp only [prod, Set.Sum.elim_range, boxProd_adj, mulCayley_adj', mem_union, mem_range,
    Function.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, ne_eq, Prod.mk.injEq]
  simp only [exists_or, or_and_right, exists_exists_eq_and, Prod.mk_mul_mk, mul_one,
    Prod.mk.injEq]
  grind

theorem wordLength_prod (x : G × H) :
    (P.prod Q).wordLength x = P.wordLength x.1 + Q.wordLength x.2 := by
  have h := (P.prod Q).mulCayley_edist 1 x
  rw [mulCayley_prod, edist_boxProd, P.mulCayley_edist, Q.mulCayley_edist] at h
  simpa [← Nat.cast_add] using h.symm

end Group.Generators
