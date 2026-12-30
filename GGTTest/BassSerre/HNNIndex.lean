/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.BassSerre.HNNIndex
import GGT.BassSerre.HNNOneEnd
import GGT.Metric.FreeProduct
import GGT.Metric.Prod
import GGT.Growth.Integers

/-!
# Matching all source cosets need not transfer commensuration to the target

**Source.** Conner and Mihalik, [Corollary 5](https://arxiv.org/pdf/0912.5357#page=5).
The HNN extension centralises a coordinate axis. The base embeds isometrically.
-/

open SimpleGraph HNNExtension BassSerre.HNN Subgroup Set
open scoped Pointwise

set_option linter.privateModule false

namespace HNNIndexChecks

abbrev Z := Multiplicative ℤ
abbrev Plane := Z × Z
abbrev axis := (MonoidHom.inl Z Z).range
abbrev attach := MulEquiv.refl axis
abbrev E := HNNExtension Plane axis axis attach
abbrev P := Int.unitStep.prod Int.unitStep
abbrev Q := generators attach P
abbrev i : Plane →* E := of

theorem axis_index : Infinite (Plane ⧸ axis) := by
  apply Infinite.of_injective (fun z : Z ↦ (↑((1, z) : Plane) : Plane ⧸ axis))
  intro x y h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp h
  have he : 1 = x⁻¹ * y := congrArg Prod.snd hz
  exact inv_mul_eq_one.mp he.symm

example : (base attach).IsQNormal := by
  have h : Function.Injective (MonoidHom.inl Z Z) := fun _ _ e ↦ congrArg Prod.fst e
  have : Infinite axis := Infinite.of_injective _ (MonoidHom.ofInjective h).injective
  exact isQNormal_base attach

theorem target : Commensurable.commensurator (base attach) ≠ ⊤ := by
  intro h
  exact @_root_.not_finite (Plane ⧸ axis) axis_index ((commensurator_base_iff attach).mp h).1

example : Commensurable.commensurator (base (MulEquiv.refl (⊤ : Subgroup Plane))) = ⊤ :=
  commensurator_base _

theorem length (x : Plane) : Q.wordLength (i x) = P.wordLength x := by
  apply le_antisymm
  · simpa using P.wordLength_map_le Q i (C := 1)
      (fun j ↦ Q.wordLength_val_le_one (some j)) x
  · let r : E →* Plane := HNNExtension.lift (MonoidHom.id Plane) 1 (by intro a; simp [attach])
    have h (j) : P.wordLength (r (Q.val j)) ≤ 1 := by
      cases j with
      | none => simp [r, Q, generators]
      | some j => simpa [r, Q, generators] using P.wordLength_val_le_one j
    simpa [r, i] using Q.wordLength_map_le P r h (i x)

theorem embedding {G H ι κ : Type*} [Group G] [Group H]
    (S : Group.Generators G ι) (T : Group.Generators H κ)
    (j : G →* H) (hj : ∀ x, T.wordLength (j x) = S.wordLength x) :
    let := S.mulCayley_connected.vertexMetric
    let := T.mulCayley_connected.vertexMetric
    Metric.QuasiIsometricEmbedding j := by
  let := S.mulCayley_connected.vertexMetric
  let := T.mulCayley_connected.vertexMetric
  have he (x y : G) : Dist.dist (j x) (j y) = Dist.dist x y := by
    change ((mulCayley (range T.val)).dist (j x) (j y) : ℝ) =
      (mulCayley (range S.val)).dist x y
    rw [T.mulCayley_dist, S.mulCayley_dist, ← map_inv, ← map_mul, hj]
  exact ⟨1, 0, le_rfl, le_rfl, by simp [he]⟩

theorem source : Commensurable.commensurator (⊤ : Subgroup Plane) = ⊤ := by
  apply top_unique
  intro g _
  rw [Commensurable.commensurator_mem_iff]
  simp only [smul_top, Commensurable.top_right_iff]
  infer_instance

example : ∀ x, ∃ y, Q.MatchesCosets i ⊤ (base attach) x y := by
  intro x
  refine ⟨1, ?_⟩
  have he : i '' (x • (↑(⊤ : Subgroup Plane) : Set Plane)) = (base attach : Set E) := by
    ext z
    simp [base, i]
  unfold Group.Generators.MatchesCosets
  rw [he, one_smul]
  exact ⟨.of_subset Set.Subset.rfl, .of_subset Set.Subset.rfl⟩

example : ¬∀ y, ∃ x, Q.MatchesCosets i ⊤ (base attach) x y :=
  fun hr ↦ target (P.commensurator_eq_top_of_target_matches Q
    (embedding P Q i length) source hr)

section Compare

variable {G ι : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (S : Group.Generators (HNNExtension G A B φ) ι) [Finite ι] {f : HNNExtension G A B φ → E}
    (hf : let := S.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)

include hf

example [Finite (G ⧸ B)]
    (h₀ : Q.MatchesCosets f (base φ) (base attach) 1 1)
    (h₁ : Q.MatchesCosets f (base φ) (base attach) t t) : False :=
  @_root_.not_finite (Plane ⧸ axis) axis_index
    ((indices_iff_of_edge_matches φ attach S Q hf h₀ h₁).2.mp inferInstance)

example [Finite (G ⧸ A)] [Finite (G ⧸ B)]
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base φ) (base attach) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base φ) (base attach) x y) : False :=
  @_root_.not_finite (Plane ⧸ axis) axis_index
    ((indices_iff_of_base_matches φ attach S Q hf hl hr).mp
      ⟨inferInstance, inferInstance⟩).1

end Compare

/- The two relative indices can differ. This test needs no finite generating family. -/

abbrev Seq := ℕ → Z
abbrev tailGroup := (Pi.evalMonoidHom (fun _ : ℕ ↦ Z) 0).ker

def shift : (⊤ : Subgroup Seq) ≃* tailGroup where
  toFun x := ⟨fun n ↦ Nat.casesOn (motive := fun _ ↦ Z) n 1 x.val, rfl⟩
  invFun y := ⟨fun n ↦ y.val (n + 1), trivial⟩
  left_inv _ := rfl
  right_inv y := by
    ext n
    cases n with
    | zero => exact (show y.val 0 = 1 from y.property).symm
    | succ => rfl
  map_mul' x y := by
    ext n
    cases n with
    | zero => exact (one_mul (1 : Z)).symm
    | succ => rfl

theorem tail_index : Infinite (Seq ⧸ tailGroup) := by
  apply Infinite.of_injective (fun z : Z ↦ (↑(fun _ : ℕ ↦ z) : Seq ⧸ tailGroup))
  intro x y h
  exact inv_mul_eq_one.mp (show x⁻¹ * y = 1 from QuotientGroup.eq.mp h)

abbrev ShiftGroup := HNNExtension Seq ⊤ tailGroup shift

example : ¬(MulAut.conj (t : ShiftGroup) • base shift).IsFiniteRelIndex (base shift) := by
  rw [finiteRelIndex_forward_iff]
  exact fun h ↦ @_root_.not_finite (Seq ⧸ tailGroup) tail_index h

example : (base shift).IsFiniteRelIndex (MulAut.conj (t : ShiftGroup) • base shift) := by
  rw [finiteRelIndex_reverse_iff]
  infer_instance

end HNNIndexChecks
