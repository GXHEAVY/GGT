/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.Hyperbolicity
public import GGT.Examples.LatticeTriangles
public import GGT.Examples.LatticeEnds
public import GGT.Examples.WallpaperP4
public import GGT.Tree.Hyperbolicity
public import GGT.Ends.TwoEnded
public import GGT.Growth.AbelianSubgroup

/-!
# Hyperbolicity of virtually abelian groups

**Sources.** Löh,
[§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174)
and Behrstock,
[Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8).
Combine the lattice examples with finite-index invariance and the two-ended criterion.
-/

public section

open Group SimpleGraph

namespace IntLattice

open PeriodicLine

/-- No choice of finite generators can remove the lattice obstruction. -/
theorem wordHyperbolic_iff (d : ℕ) : WordHyperbolic (Lattice d) ↔ d ≤ 1 := by
  constructor
  · intro h
    obtain ⟨C, hc⟩ := (cube d).wordHyperbolic_iff_thin.mp h
    by_contra! hn
    exact cube_not_thin hn C hc
  · intro h
    interval_cases d
    · exact WordHyperbolic.of_finite _
    · exact (invariant.wordHyperbolic_iff connected 0).mpr
        ⟨_, connected.hasThinTriangles_of_bound isTree.hasGromovProductBound⟩

/-- There is no quasi-isometric embedding of a higher-rank lattice into
any hyperbolic group with a finite generating family. -/
theorem no_embedding_of_wordHyperbolic {d : ℕ} (hd : 2 ≤ d)
    {G ι κ : Type*} [Group G] [Finite ι] [Finite κ] (P : Generators (Lattice d) ι)
    (Q : Generators G κ) (h : WordHyperbolic G) (f : Lattice d → G) :
    ¬P.IsQuasiIsometricEmbedding Q f :=
  fun hf ↦ (not_le.mpr hd) ((wordHyperbolic_iff d).mp (P.wordHyperbolic_of_embedding Q hf h))

theorem wordHyperbolic_iff_of_finiteIndex {G : Type*} [Group G] [FG G] {d : ℕ}
    (f : Lattice d →* G) (hf : Function.Injective f) [f.range.FiniteIndex] :
    WordHyperbolic G ↔ d ≤ 1 := by
  have := (cube d).fg
  exact (Group.wordHyperbolic_iff_of_finiteIndex f hf).symm.trans (wordHyperbolic_iff d)

end IntLattice

/-- Among finitely generated virtually abelian groups the hyperbolic ones
are exactly the virtually cyclic groups, including the finite groups. -/
theorem Group.wordHyperbolic_iff_of_abelian_subgroup {G : Type*} [Group G] [FG G]
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H] :
    WordHyperbolic G ↔ IsVirtuallyCyclic G := by
  rcases finite_or_infinite G with h | h
  · exact iff_of_true (WordHyperbolic.of_finite _) inferInstance
  obtain ⟨d, f, hf, hfi⟩ := H.exists_finiteIndex_lattice
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (show FG G from inferInstance)
  have hd := IntLattice.card_ends_of_finiteIndex P f hf
  have hn : d ≠ 0 := by
    rintro rfl
    have := (Subgroup.finite_iff_finite_and_finiteIndex f.range).mpr
      ⟨(Set.finite_range f).to_subtype, hfi⟩
    exact _root_.not_finite G
  rw [IntLattice.wordHyperbolic_iff_of_finiteIndex f hf,
    ← (and_iff_right h : Infinite G ∧ IsVirtuallyCyclic G ↔ IsVirtuallyCyclic G),
    ← P.card_ends_eq_two_iff, hd, ite_eq_right hn]
  split <;> omega

theorem WallpaperP4.not_wordHyperbolic : ¬WordHyperbolic G := by
  have := generators.fg
  rw [IntLattice.wordHyperbolic_iff_of_finiteIndex translation SemidirectProduct.inl_injective]
  decide
