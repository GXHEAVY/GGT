/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.EndTopology
public import GGT.Ends.Hopf
public import GGT.Topology.Cantor

/-!
# Cantor spaces of graph ends

**Source.** Druţu and Kapovich,
[Theorem 9.22(1), p. 295](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=315).
We apply the finite-cut topology to graphs with finitely many vertex orbits.
Three distinct ends suffice for the Cantor conclusion.
-/

public section

open Set Opposite TopologicalSpace
open scoped SimpleGraph.EndTopology

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} (c : D.Connected) [D.LocallyFinite]

/-- Count the cuts and the choices at each cut separately. -/
theorem Connected.secondCountable_ends (c : D.Connected) : SecondCountableTopology D.end := by
  obtain ⟨o⟩ := c.nonempty
  have : Countable V := countable_univ_iff.mp <|
    (countable_iUnion fun n ↦ (c.finite_closedBall o n).countable).mono fun x _ ↦
      mem_iUnion.mpr ⟨D.dist x o, show D.dist x o ≤ D.dist x o from le_rfl⟩
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  let B (p : Σ K : Finset V, D.ComponentCompl K) := {e : D.end | e.val (op p.1) = p.2}
  have hb : IsTopologicalBasis (range B) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨K, C⟩, rfl⟩
      exact isOpen_ends_iff.mpr fun e he ↦ ⟨K, fun _ h ↦ Eq.trans h he⟩
    · intro e U he hu
      obtain ⟨K, hK⟩ := isOpen_ends_iff.mp hu e he
      exact ⟨endCylinder e K, ⟨⟨K, e.val (op K)⟩, rfl⟩, rfl, hK⟩
  exact hb.secondCountableTopology (countable_range B)

theorem Connected.cantor_ends_of_perfect (c : D.Connected)
    [Nonempty D.end] [PerfectSpace D.end] : Nonempty (D.end ≃ₜ (ℕ → Bool)) := by
  have := c.compactSpace_ends
  have := c.secondCountable_ends
  exact CantorCoding.nonempty_homeomorph

namespace InvariantUnder

variable {G : Type*} [Group G] [MulAction G V] (ha : D.InvariantUnder G)
    [Finite (MulAction.orbitRel.Quotient G V)]

include ha c

theorem perfect_ends {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    PerfectSpace D.end := by
  refine ⟨preperfect_iff_nhds.mpr fun e _ U hu ↦ ?_⟩
  obtain ⟨K, hk⟩ := mem_nhds_end_iff.mp hu
  obtain ⟨y, hy, he⟩ := ha.no_isolated_end c hab had hbd e K
  exact ⟨y, ⟨hk he, mem_univ _⟩, hy⟩

theorem cantor_ends {a b d : D.end} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Nonempty (D.end ≃ₜ (ℕ → Bool)) := by
  have : Nonempty D.end := ⟨a⟩
  have := ha.perfect_ends c hab had hbd
  exact c.cantor_ends_of_perfect

end InvariantUnder

end SimpleGraph

open SimpleGraph

/-- With any finite generating family, infinitely many ends form a Cantor space. -/
theorem Group.Generators.cantor_ends {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) [Infinite (mulCayley (range P.val)).end] :
    Nonempty ((mulCayley (range P.val)).end ≃ₜ (ℕ → Bool)) := by
  classical
  let D := mulCayley (range P.val)
  let := P.mulCayley_locallyFinite
  have ha : D.InvariantUnder G := fun _ _ _ ↦ mulCayley_adj_mul_iff_right
  have := (MulAction.pretransitive_iff_subsingleton_quotient G G).mp inferInstance
  obtain ⟨a, b, hab⟩ := exists_pair_ne D.end
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset ({a, b} : Finset D.end)
  have hd' : d ≠ a ∧ d ≠ b := by simpa using hd
  exact ha.cantor_ends P.mulCayley_connected hab hd'.1.symm hd'.2.symm
