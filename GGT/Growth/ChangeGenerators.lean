/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Subexponential
public import GGT.Growth.WordLength
public import GGT.GroupAction.SchreierBall

/-!
# Changing generators in Schreier balls

**Source.** Clara Löh, *Geometric Group Theory*,
[Proposition 4.2.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
compares word metrics. We apply the comparison to a fixed action and point. This suffices
for invariance of subexponential orbit growth without assuming transitivity.
-/

@[expose] public section

namespace Group.Generators

variable {G ι κ X : Type*} [Group G] [MulAction G X] (P : Generators G ι) (Q : Generators G κ)

/-- A length bound transfers to every orbit, with the same constant at every centre. -/
theorem schreierBall_subset_of_wordLength_le {C : ℕ}
    (h : ∀ g, Q.wordLength g ≤ C * P.wordLength g) (x : X) (r : ℕ) :
    P.schreierBall x r ⊆ Q.schreierBall x (C * r) := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := P.mem_schreierBall_iff.mp hy
  exact Q.mem_schreierBall_iff.mpr ⟨g, (h g).trans (Nat.mul_le_mul_left C hg), rfl⟩

variable [Finite ι] [Finite κ]

/-- One constant works in both directions and for all centres and radii. -/
theorem exists_schreierBall_comparison (X : Type*) [MulAction G X] :
    ∃ C : ℕ, 0 < C ∧ ∀ (x : X) (r : ℕ),
      P.schreierBall x r ⊆ Q.schreierBall x (C * r) ∧
      Q.schreierBall x r ⊆ P.schreierBall x (C * r) := by
  obtain ⟨C, hC, h⟩ := P.exists_wordLength_comparison Q
  exact ⟨C, hC, fun x r ↦
    ⟨P.schreierBall_subset_of_wordLength_le Q (fun g ↦ (h g).1) x r,
      Q.schreierBall_subset_of_wordLength_le P (fun g ↦ (h g).2) x r⟩⟩

/-- Subexponential growth at a point is independent of the finite generating family. -/
theorem subexponential_schreierBall_iff (x : X) :
    HasSubexponentialGrowth (fun r ↦ (P.schreierBall x r).ncard) ↔
      HasSubexponentialGrowth (fun r ↦ (Q.schreierBall x r).ncard) := by
  obtain ⟨C, hC, h⟩ := P.exists_schreierBall_comparison Q X
  constructor
  · exact fun hv ↦ (hv.comp_mul hC).mono fun r ↦
      Set.ncard_le_ncard (h x r).2 (P.finite_schreierBall x _)
  · exact fun hv ↦ (hv.comp_mul hC).mono fun r ↦
      Set.ncard_le_ncard (h x r).1 (Q.finite_schreierBall x _)

/-- In particular, the growth hypothesis of the group amenability theorem is intrinsic. -/
theorem subexponential_wordBall_iff :
    HasSubexponentialGrowth (fun r ↦ {g | P.wordLength g ≤ r}.ncard) ↔
      HasSubexponentialGrowth (fun r ↦ {g | Q.wordLength g ≤ r}.ncard) := by
  simpa [schreierBall_eq_image] using P.subexponential_schreierBall_iff Q (1 : G)

end Group.Generators
