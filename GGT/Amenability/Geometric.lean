/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Doubling
public import GGT.Amenability.Foelner
public import GGT.Metric.VertexExpansion

/-!
# The geometric criterion for amenability of an action

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Observation 9 and Theorems 32 and 51](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
We work with the simple Schreier graph of a finite generating family, assuming
connectedness. The left regular action gives the Cayley graph by inversion.
-/

public section

namespace Group.Generators

open Set SimpleGraph MulAction

variable {G X V ι : Type*} [Group G] [MulAction G X] {D : SimpleGraph V}
    (P : Generators G ι) (e : P.simpleSchreier X ≃g D) (c : D.Connected)

include e

/-- A paradoxical decomposition moves every point a uniformly bounded distance. -/
theorem exists_doublesAt_of_not_amenable (h : ¬ HasInvariantProbability G X) :
    ∃ r : ℕ, D.DoublesAt r := by
  obtain ⟨f, K, hk, hf⟩ := isParadoxical_iff_not_amenable.mpr h
  obtain ⟨r, hr⟩ := (hk.image P.wordLength).bddAbove
  let u := fun p : Bool × V ↦ e (f (p.1, e.symm p.2))
  have hi : Function.Injective u := by
    intro p q he
    have he' := f.injective (e.injective he)
    exact Prod.ext (congrArg (Prod.fst (β := X)) he') (e.symm.injective (congrArg Prod.snd he'))
  refine ⟨r, doublesAt_of_injective hi fun p ↦ ?_⟩
  obtain ⟨g, hg, he⟩ := hf (p.1, e.symm p.2)
  have hm := P.mem_schreierBall_iff.mpr ⟨g, hr (mem_image_of_mem _ hg), he.symm⟩
  have hd := (P.mem_schreierBall_iff_edist_le _ _ _).mp hm
  rw [← e.edist_eq] at hd
  rw [SimpleGraph.dist_comm]
  apply ENat.toNat_le_of_le_natCast
  simpa [u] using hd

variable [Finite ι]

include c

/-- Each ball in the graph is bounded by the corresponding word ball. -/
theorem schreier_ball_bound (x : V) (r : ℕ) :
    {y | D.dist y x ≤ r}.Finite ∧
      {y | D.dist y x ≤ r}.ncard ≤ {g | P.wordLength g ≤ r}.ncard := by
  have hm : MapsTo e.symm {y | D.dist y x ≤ r} (P.schreierBall (e.symm x) r) := by
    intro y hy
    change D.dist y x ≤ r at hy
    rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.dist,
      ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (c _ _))] at hy
    rwa [P.mem_schreierBall_iff_edist_le, e.symm.edist_eq]
  have hf := P.finite_schreierBall (e.symm x) r
  exact ⟨(hf.preimage e.symm.injective.injOn).subset hm,
    (ncard_le_ncard_of_injOn e.symm (fun _ hy ↦ hm hy) e.symm.injective.injOn hf).trans
      (P.ncard_schreierBall_le _ _)⟩

/-- The local finiteness required by Hall's theorem follows from the finite alphabet. -/
@[instance_reducible]
noncomputable def locallyFinite_of_schreierIso : D.LocallyFinite := fun x ↦
  ((P.schreier_ball_bound e c x 1).1.subset (show D.neighborSet x ⊆ _ from
    fun _ hy ↦ (dist_eq_one_iff_adj.mpr (Adj.symm hy)).le)).fintype

theorem not_amenable_iff_doubling :
    ¬ HasInvariantProbability G X ↔ ∃ r, D.DoublesAt r := by
  let := P.locallyFinite_of_schreierIso e c
  exact ⟨P.exists_doublesAt_of_not_amenable e,
    fun ⟨_, h⟩ ↦ P.not_amenable_of_doublesAt e c h⟩

theorem not_amenable_iff_vertexExpansion :
    ¬ HasInvariantProbability G X ↔ D.HasVertexExpansion := by
  let := P.locallyFinite_of_schreierIso e c
  rw [P.not_amenable_iff_doubling e c, c.hasVertexExpansion_iff
    (fun r ↦ ⟨_, fun x ↦ (P.schreier_ball_bound e c x r).2⟩)]

omit e c in
/-- For a transitive action the Schreier graph is connected. -/
theorem not_amenable_iff_schreier_expansion (X : Type*) [MulAction G X] [Nonempty X]
    [IsPretransitive G X] :
    ¬ HasInvariantProbability G X ↔ (P.simpleSchreier X).HasVertexExpansion := by
  apply P.not_amenable_iff_vertexExpansion SimpleGraph.Iso.refl
  exact ⟨fun x y ↦ (P.simpleSchreier_reachable y x).mpr (exists_smul_eq G y x)⟩

omit e c in
theorem not_amenable_iff_cayley_expansion :
    ¬ HasInvariantProbability G G ↔ (mulCayley (range P.val)).HasVertexExpansion :=
  P.not_amenable_iff_vertexExpansion P.invCayleyIso P.mulCayley_connected

omit e c in
theorem not_amenable_iff_cayley_doubling :
    ¬ HasInvariantProbability G G ↔ ∃ r, (mulCayley (range P.val)).DoublesAt r :=
  P.not_amenable_iff_doubling P.invCayleyIso P.mulCayley_connected

end Group.Generators
