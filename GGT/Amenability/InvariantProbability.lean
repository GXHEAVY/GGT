/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.MeasureTheory.Group.FoelnerFilter

/-!
# Transporting invariant probabilities

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Lemma 18.24 and Theorem 18.29(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=603).
Choose one representative per orbit to pass from a free action to the group.
An injective homomorphism gives such an action by left multiplication.
-/

@[expose] public section

open Set MulAction
open scoped Pointwise ENNReal

namespace MulAction

/-- Amenability of an action in the finitely additive sense, on all subsets. -/
def HasInvariantProbability (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ m : Set X → ℝ≥0∞, m univ = 1 ∧
    (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    ∀ (g : G) (s : Set X), m (g • s) = m s

namespace HasInvariantProbability

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction G Y]

/-- Push a probability forward along an equivariant map. -/
theorem map (h : HasInvariantProbability G X) (f : X → Y)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) : HasInvariantProbability G Y := by
  obtain ⟨m, h1, hadd, hinv⟩ := h
  refine ⟨fun s ↦ m (f ⁻¹' s), h1, fun s t hd ↦ hadd _ _ (hd.preimage f), fun g s ↦ ?_⟩
  have he : f ⁻¹' (g • s) = g • (f ⁻¹' s) := by
    ext
    simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, hf]
  exact (congrArg m he).trans (hinv _ _)

/-- Every nonempty action of an amenable group admits an invariant probability. -/
theorem of_group (h : HasInvariantProbability G G) (x : X) : HasInvariantProbability G X :=
  h.map (fun g ↦ g • x) (fun g k ↦ mul_smul g k x)

/-- For a free action the converse holds as well, even with infinitely many orbits. -/
theorem of_free (h : HasInvariantProbability G X)
    (hf : ∀ x : X, Function.Injective (fun g : G ↦ g • x)) : HasInvariantProbability G G := by
  let q := Quotient.mk (orbitRel G X)
  have hex (x : X) : ∃ g : G, g • (q x).out = x :=
    (orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q x)).symm))
  choose f he using hex
  refine h.map f fun g x ↦ hf (q x).out ?_
  have hq : q (g • x) = q x := Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)
  have hg := he (g • x)
  rw [hq] at hg
  exact hg.trans (by simp only [smul_eq_mul, mul_smul, he])

/-- Amenability descends along an injective group homomorphism. -/
theorem of_injective (h : HasInvariantProbability G G) (f : H →* G)
    (hf : Function.Injective f) : HasInvariantProbability H H := by
  let : MulAction H G := MulAction.compHom G f
  obtain ⟨m, h1, hadd, hinv⟩ := h
  have ha : HasInvariantProbability H G := ⟨m, h1, hadd, fun g ↦ hinv (f g)⟩
  exact ha.of_free fun _ _ _ he ↦ hf (mul_right_cancel he)

/-- A point mass is invariant when the point is fixed by every group element. -/
theorem of_fixed (x : X) (h : ∀ g : G, g • x = x) : HasInvariantProbability G X := by
  classical
  refine ⟨fun s ↦ if x ∈ s then 1 else 0, by simp, ?_, ?_⟩
  · intro s t hd
    by_cases hx : x ∈ s
    · simp [hx, Set.disjoint_left.mp hd hx]
    · simp [hx]
  · intro g s
    simp only [mem_smul_set_iff_inv_smul_mem, h]

/-- An embedding identifies the amenability questions for its domain and range. -/
theorem range_iff {f : G →* H} (hf : Function.Injective f) :
    HasInvariantProbability f.range f.range ↔ HasInvariantProbability G G :=
  let e := MonoidHom.ofInjective hf
  ⟨fun h ↦ h.of_injective e.toMonoidHom e.injective,
    fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective⟩

end HasInvariantProbability
end MulAction
