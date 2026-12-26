/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.CouplingMaps

/-!
# Pointwise topology on controlled pairs

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=125)
uses compactness of uniformly controlled families. For discrete word metrics
we use products of finite balls and closed coordinate conditions.
-/

@[expose] public section

open Set Group Topology

namespace MulAction.CouplingMaps

attribute [local instance] leftAction rightAction

variable {G H ι κ : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [DiscreteTopology G] [DiscreteTopology H] {P : Generators G ι} {Q : Generators H κ} {C : ℕ}

/-- Each constraint uses just two evaluations and hence is closed. -/
theorem isClosed_controlled (P : Generators G ι) (Q : Generators H κ) (C : ℕ) :
    IsClosed {p | Controlled P Q C p} := by
  simp only [Controlled, ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  let S : Set (H × G) := {z | let a := P.wordLength (x⁻¹ * z.2)
                              let b := Q.wordLength (y⁻¹ * z.1)
                              a ≤ C * b + C ∧ b ≤ C * a + C}
  have hc : Continuous (fun p : (G → H) × (H → G) ↦ (p.1 x, p.2 y)) :=
    ((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply y).comp continuous_snd)
  exact (isClosed_discrete S).preimage hc

/-- Both values at the identity lie in prescribed finite balls. -/
def window (P : Generators G ι) (Q : Generators H κ) (C R : ℕ) : Set (Pairs P Q C) :=
  {p | Q.wordLength (p.val.1 1) ≤ R ∧ P.wordLength (p.val.2 1) ≤ R}

omit [DiscreteTopology G] [DiscreteTopology H] in
theorem continuous_coordinates :
    Continuous (fun p : Pairs P Q C ↦ (p.val.1 1, p.val.2 1)) :=
  ((continuous_apply 1).comp continuous_subtypeVal.fst).prodMk
    ((continuous_apply 1).comp continuous_subtypeVal.snd)

theorem isOpen_window (R : ℕ) : IsOpen (window P Q C R) :=
  (isOpen_discrete {z : H × G | Q.wordLength z.1 ≤ R ∧ P.wordLength z.2 ≤ R}).preimage
    continuous_coordinates

variable [Finite ι] [Finite κ]

theorem isCompact_window (R : ℕ) : IsCompact (window P Q C R) := by
  let S (x : G) := {y | Q.wordLength y ≤ C * (P.wordLength x + R) + C}
  let T (y : H) := {x | P.wordLength x ≤ C * (Q.wordLength y + R) + C}
  have hs : IsCompact (Set.pi univ S) :=
    isCompact_univ_pi fun x ↦ (Q.finite_wordBall _).isCompact
  have ht : IsCompact (Set.pi univ T) :=
    isCompact_univ_pi fun y ↦ (P.finite_wordBall _).isCompact
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  refine (hs.prod ht).of_isClosed_subset ?_ ?_
  · have hcl : IsClosed (window P Q C R) :=
      (isClosed_discrete {z : H × G | Q.wordLength z.1 ≤ R ∧ P.wordLength z.2 ≤ R}).preimage
        continuous_coordinates
    exact (IsClosed.isClosedEmbedding_subtypeVal (isClosed_controlled P Q C)).isClosedMap _ hcl
  · rintro _ ⟨p, ⟨hu, hv⟩, rfl⟩
    constructor
    · intro x _
      have h := (p.property x 1).2
      rw [inv_one, one_mul] at h
      have hb := P.wordLength_mul_le x⁻¹ (p.val.2 1)
      rw [P.wordLength_inv] at hb
      exact h.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left C (hb.trans (Nat.add_le_add_left hv _))) _)
    · intro y _
      have h := (p.property 1 y).1
      rw [inv_one, one_mul] at h
      have hb := Q.wordLength_mul_le y⁻¹ (p.val.1 1)
      rw [Q.wordLength_inv] at hb
      exact h.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left C (hb.trans (Nat.add_le_add_left hu _))) _)

theorem locallyCompact : LocallyCompactSpace (Pairs P Q C) := by
  have : WeaklyLocallyCompactSpace (Pairs P Q C) := by
    constructor
    intro p
    let R := max (Q.wordLength (p.val.1 1)) (P.wordLength (p.val.2 1))
    exact ⟨_, isCompact_window R, (isOpen_window R).mem_nhds ⟨le_max_left _ _, le_max_right _ _⟩⟩
  infer_instance

end MulAction.CouplingMaps
