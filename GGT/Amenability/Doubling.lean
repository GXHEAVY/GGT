/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Piecewise
public import GGT.Metric.Doubling
public import GGT.Ends.Cayley

/-!
# Doubling of a Schreier graph obstructs amenability

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Observation 9 and Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf).
The graph is allowed to be given in different coordinates. In particular
inversion identifies left Schreier moves with right Cayley steps.
-/

public section

open SimpleGraph MulAction Set

namespace Group.Generators

variable {G ι X V : Type*} [Group G] [MulAction G X] (P : Generators G ι) [Finite ι]

/-- Bounded moves in a connected Schreier graph come from a finite word ball. -/
theorem not_amenable_of_doublesAt {D : SimpleGraph V} (e : P.simpleSchreier X ≃g D)
    (c : D.Connected) [D.LocallyFinite] {r : ℕ} (h : D.DoublesAt r) :
    ¬ HasInvariantProbability G X := by
  obtain ⟨f, hf⟩ := (c.doublesAt_iff r).mp h
  let u (p : Bool × X) := e.symm (f (p.1, e p.2))
  have hi : Function.Injective u := by
    intro p q he
    have he' := f.injective (e.symm.injective he)
    exact Prod.ext (congrArg (Prod.fst (β := V)) he') (e.injective (congrArg Prod.snd he'))
  intro ha
  apply ha.no_two_copies hi (P.finite_wordBall r)
  intro p
  have hd : D.dist (e (u p)) (e p.2) ≤ r := by
    rw [SimpleGraph.dist_comm]
    simpa [u] using hf (p.1, e p.2)
  have he : D.edist (e (u p)) (e p.2) ≤ r := by
    rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.dist,
      ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (c _ _))] at hd
    exact hd
  rw [e.edist_eq, ← P.mem_schreierBall_iff_edist_le] at he
  obtain ⟨g, hg, hu⟩ := P.mem_schreierBall_iff.mp he
  exact ⟨g, hg, hu.symm⟩

/-- A uniform positive lower bound on external vertex expansion rules out
a left invariant finitely additive probability on the group. -/
theorem not_amenable_of_expansion {k : ℕ} (hk : 0 < k)
    (h : ∀ s : Finset G, s.card ≤ ((mulCayley (range P.val)).externalBoundary s).ncard * k) :
    ¬ HasInvariantProbability G G := by
  let := P.mulCayley_locallyFinite
  exact P.not_amenable_of_doublesAt P.invCayleyIso P.mulCayley_connected
    (P.mulCayley_connected.doublesAt_of_expansion hk h)

end Group.Generators
