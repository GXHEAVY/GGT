/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WordComparison

/-!
# Set-theoretic couplings

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.5.1 and Proposition 4.5.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=121).
We write the right action of H as a left action by inverses. A finite cover
is specified by a finite set of possible moves back into the common domain.
-/

@[expose] public section

open Set Group

namespace MulAction

variable {G H X : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]

/-- The conditions on H and the translates of the domain by G. -/
structure CouplingSide (G H : Type*) [Group G] [Group H] [MulAction G X] [MulAction H X]
    (K : Set X) : Prop where
  /-- Every H-orbit meets the domain. -/
  cover : ∀ x : X, ∃ h : H, h • x ∈ K
  /-- Only finitely many elements of H can carry a domain point back into it. -/
  overlaps : {h : H | ∃ x ∈ K, h • x ∈ K}.Finite
  /-- Each G-translate lies in finitely many H-translates. -/
  moves : ∀ g : G, ∃ F : Set H, F.Finite ∧ ∀ x ∈ K, ∃ h ∈ F, h • g • x ∈ K

/-- A set-theoretic coupling on the specified space with commuting actions. -/
def SetCoupling (G H X : Type*) [Group G] [Group H] [MulAction G X] [MulAction H X] : Prop :=
  Nonempty X ∧ SMulCommClass G H X ∧ ∃ K : Set X, CouplingSide G H K ∧ CouplingSide H G K

namespace CouplingSide

variable {K : Set X} (h : CouplingSide G H K) {ι κ : Type*}
  (P : Generators G ι) (Q : Generators H κ) [Finite ι]

include h

/-- The finitely many signed generators require only bounded moves. -/
theorem generator_moves :
    ∃ C : ℕ, ∀ (a : ι × Bool) (x : X), x ∈ K →
      ∃ t : H, Q.wordLength t ≤ C ∧ t • P.wordProd [a] • x ∈ K := by
  choose F hf hm using fun a ↦ h.moves (P.wordProd [a])
  have hu := finite_iUnion hf
  obtain ⟨C, hc⟩ := (hu.image Q.wordLength).bddAbove
  refine ⟨C, fun a x hx ↦ ?_⟩
  obtain ⟨t, ht, he⟩ := hm a x hx
  exact ⟨t, hc ⟨t, mem_iUnion.mpr ⟨a, ht⟩, rfl⟩, he⟩

variable [SMulCommClass G H X]

/-- Follow a shortest word one letter at a time, returning to the domain. -/
theorem word_moves :
    ∃ C : ℕ, ∀ (g : G) (x : X), x ∈ K →
      ∃ t : H, Q.wordLength t ≤ C * P.wordLength g ∧ t • g • x ∈ K := by
  obtain ⟨C, hc⟩ := h.generator_moves P Q
  refine ⟨C, fun g x hx ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => exact ⟨1, by simp, by simpa⟩
  | cons a w ih =>
    obtain ⟨t, ht, htx⟩ := ih
    obtain ⟨s, hs, hsx⟩ := hc a _ htx
    refine ⟨s * t, (Q.wordLength_mul_le _ _).trans ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_succ, Nat.add_comm (C * w.length)]
      exact Nat.add_le_add hs ht
    · rw [show P.wordProd (a :: w) = P.wordProd [a] * P.wordProd w from
        P.wordProd_append [a] w, mul_smul, mul_smul, ← smul_comm (P.wordProd [a]) t]
      exact hsx

/-- If two translates meet then their translating elements have comparable lengths. -/
theorem length_bound :
    ∃ C D : ℕ, ∀ (g : G) (t : H) (x : X), x ∈ K → t • g • x ∈ K →
      Q.wordLength t ≤ C * P.wordLength g + D := by
  obtain ⟨C, hc⟩ := h.word_moves P Q
  obtain ⟨D, hd⟩ := (h.overlaps.image Q.wordLength).bddAbove
  refine ⟨C, D, fun g t x hx htx ↦ ?_⟩
  obtain ⟨s, hs, hsx⟩ := hc g x hx
  have hts : Q.wordLength (t * s⁻¹) ≤ D :=
    hd ⟨_, ⟨_, hsx, by rwa [mul_smul, inv_smul_smul]⟩, rfl⟩
  rw [Nat.add_comm]
  simpa only [inv_mul_cancel_right] using
    (Q.wordLength_mul_le (t * s⁻¹) s).trans (Nat.add_le_add hts hs)

end CouplingSide

/-- The two group coordinates return the chosen point to the common domain. -/
def Matched (K : Set X) (x : X) (g : G) (t : H) : Prop := g⁻¹ • t⁻¹ • x ∈ K

namespace Matched

variable [SMulCommClass G H X] {K : Set X} {x : X} {g g' : G} {t t' : H}

theorem symm (h : Matched K x g t) : Matched K x t g := by
  unfold Matched at *
  rwa [← smul_comm]

theorem move (h : Matched K x g t) (g' : G) (t' : H) :
    (t⁻¹ * t') • (g⁻¹ * g') • (g'⁻¹ • t'⁻¹ • x) ∈ K := by
  rw [mul_smul, mul_smul, smul_inv_smul, ← smul_comm g⁻¹ t', smul_inv_smul,
    ← smul_comm g⁻¹ t⁻¹]
  exact h

end Matched

namespace SetCoupling

/-- The chosen comparison works for arbitrary finite generating families. -/
theorem exists_quasiIsometry {ι κ : Type*} [Finite ι] [Finite κ] (h : SetCoupling G H X)
    (P : Generators G ι) (Q : Generators H κ) : ∃ f, P.IsQuasiIsometry Q f := by
  obtain ⟨⟨x⟩, hc, K, ht, hg⟩ := h
  have := SMulCommClass.symm G H X
  have hex (g : G) : ∃ t : H, Matched K x g t := by
    obtain ⟨t, htx⟩ := ht.cover (g⁻¹ • x)
    exact ⟨t⁻¹, by rwa [Matched, inv_inv, smul_comm]⟩
  choose f hf using hex
  obtain ⟨A, B, hA⟩ := ht.length_bound P Q
  obtain ⟨C, D, hC⟩ := hg.length_bound Q P
  have upper (g k : G) (t : H) (h : Matched K x k t) :
      Q.wordLength ((f g)⁻¹ * t) ≤ A * P.wordLength (g⁻¹ * k) + B :=
    hA _ _ _ h ((hf g).move k t)
  have lower (g k : G) :
      P.wordLength (g⁻¹ * k) ≤ C * Q.wordLength ((f g)⁻¹ * f k) + D :=
    hC _ _ _ (hf k).symm ((hf g).symm.move (f k) k)
  let L := max A C + 1
  have ha : A ≤ L := (le_max_left _ _).trans (Nat.le_succ _)
  have hc' : C ≤ L := (le_max_right _ _).trans (Nat.le_succ _)
  refine ⟨f, P.isQuasiIsometry_of_bounds Q f (C := L) (R := max B D) (Nat.succ_pos _)
    (fun g k ↦ ?_) (fun t ↦ ?_)⟩
  · exact ⟨(upper g k _ (hf k)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (le_max_left _ _)),
      (lower g k).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc') (le_max_right _ _))⟩
  · obtain ⟨g, hgt⟩ := hg.cover (t⁻¹ • x)
    have hm : Matched K x g⁻¹ t := by rwa [Matched, inv_inv]
    exact ⟨g⁻¹, (upper _ _ _ hm).trans (by simp)⟩

theorem quasiIsometric [FG G] [FG H] (h : SetCoupling G H X) : QuasiIsometric G H := by
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG G)
  obtain ⟨_, ⟨Q⟩⟩ := fg_iff_nonempty_finite_generators.mp (inferInstance : FG H)
  exact (P.quasiIsometric_iff Q).mpr (h.exists_quasiIsometry P Q)

end SetCoupling

end MulAction
