/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BoxProd
public import GGT.Ends.Cayley
public import GGT.Metric.Prod
public import GGT.Growth.FiniteIndexMetric

/-!
# One end for a direct product of infinite groups

**Sources.** Woess,
[§21](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245)
and Druţu and Kapovich, [Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=309).
Project the given generators to each factor and allow the resulting letters
to act separately. Changing back preserves the end count.
-/

public section

namespace Group.Generators

open SimpleGraph Set

variable {G H L ι κ : Type*} [Group G] [Group H] [Group L] [Finite ι] [Finite κ]

/-- Finite-index inclusions preserve the end count for any finite generating families. -/
theorem card_ends_of_finiteIndex (P : Generators G ι) (Q : Generators H κ)
    (f : G →* H) (hf : Function.Injective f) [f.range.FiniteIndex] :
    Nat.card (mulCayley (range Q.val)).end = Nat.card (mulCayley (range P.val)).end := by
  obtain ⟨F, _⟩ := P.exists_ends_equiv Q (P.isQuasiIsometry_of_finiteIndex Q f hf)
  exact (Nat.card_congr F).symm

variable [Infinite G] [Infinite H]

theorem card_ends_prod (P : Generators (G × H) ι) :
    Nat.card (mulCayley (range P.val)).end = 1 := by
  let A := P.map (MonoidHom.fst G H) Prod.fst_surjective
  let B := P.map (MonoidHom.snd G H) Prod.snd_surjective
  obtain ⟨F, _⟩ := P.changeGenerators_ends (A.prod B)
  rw [Nat.card_congr F, mulCayley_prod]
  exact A.mulCayley_connected.card_ends_boxProd B.mulCayley_connected

theorem card_ends_of_equiv_prod (P : Generators L ι) (e : L ≃* G × H) :
    Nat.card (mulCayley (range P.val)).end = 1 := by
  have : e.toMonoidHom.range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.mpr e.surjective]
    infer_instance
  let Q := P.map e.toMonoidHom e.surjective
  exact (P.card_ends_of_finiteIndex Q e.toMonoidHom e.injective).symm.trans Q.card_ends_prod

end Group.Generators
