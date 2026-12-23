/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Stabilizers
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Amenable extensions

**Source.** Clara Löh, *Ergodic Theory of Groups*,
[Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151).
Apply the stabiliser criterion to the action on the target by left translation.
Surjectivity is needed only to deduce amenability of the target.
-/

public section

open Set
open scoped Pointwise

namespace MulAction.HasInvariantProbability

variable {G H : Type*} [Group G] [Group H]

/-- Invariant probabilities push forward through quotient maps. -/
theorem of_surjective (h : HasInvariantProbability G G) (f : G →* H)
    (hf : Function.Surjective f) : HasInvariantProbability H H := by
  obtain ⟨m, h1, hadd, hinv⟩ := h
  refine ⟨fun s ↦ m (f ⁻¹' s), h1, fun s t hd ↦ hadd _ _ (hd.preimage f), ?_⟩
  intro y s
  obtain ⟨g, rfl⟩ := hf y
  have he : f ⁻¹' (f g • s) = g • (f ⁻¹' s) := by
    ext x
    simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, map_mul, map_inv]
  exact (congrArg m he).trans (hinv g _)

/-- For a map into an amenable group the only remaining test is its kernel. -/
theorem of_ker (h : HasInvariantProbability H H) (f : G →* H)
    (hk : HasInvariantProbability f.ker f.ker) : HasInvariantProbability G G := by
  let : MulAction G H := MulAction.compHom H f
  obtain ⟨m, h1, hadd, hinv⟩ := h
  have ha : HasInvariantProbability G H := ⟨m, h1, hadd, fun g ↦ hinv (f g)⟩
  apply ha.of_stabilizers
  intro y
  have he : stabilizer G y = f.ker := by
    ext g
    rw [mem_stabilizer_iff, MonoidHom.mem_ker]
    change f g * y = y ↔ f g = 1
    exact mul_eq_right
  rw [he]
  exact hk

theorem extension_iff {f : G →* H} (hf : Function.Surjective f) :
    HasInvariantProbability G G ↔
      HasInvariantProbability f.ker f.ker ∧ HasInvariantProbability H H :=
  ⟨fun h ↦ ⟨h.of_injective f.ker.subtype f.ker.subtype_injective, h.of_surjective f hf⟩,
    fun h ↦ h.2.of_ker f h.1⟩

theorem quotient_iff (N : Subgroup G) [N.Normal] :
    HasInvariantProbability G G ↔
      HasInvariantProbability N N ∧ HasInvariantProbability (G ⧸ N) (G ⧸ N) := by
  have he : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
  rw [extension_iff (QuotientGroup.mk'_surjective N), he]

theorem prod_iff :
    HasInvariantProbability (G × H) (G × H) ↔
      HasInvariantProbability G G ∧ HasInvariantProbability H H := by
  let f := MonoidHom.snd G H
  have hf : Function.Surjective f := fun y ↦ ⟨(1, y), rfl⟩
  have hi : Function.Injective (MonoidHom.inl G H) :=
    fun _ _ he ↦ congrArg Prod.fst he
  have he : f.ker = (MonoidHom.inl G H).range := by
    ext ⟨a, b⟩
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    change b = 1 ↔ ∃ x, (x, (1 : H)) = (a, b)
    simp [eq_comm]
  rw [extension_iff hf, he, range_iff hi]

end MulAction.HasInvariantProbability
