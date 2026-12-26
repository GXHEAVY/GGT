/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fin.SuccPred

/-!
# Local representatives for Alexander–Spanier cohomology

**Source.** A. Connes and H. Moscovici,
[Cyclic Cohomology, the Novikov Conjecture and Hyperbolic Groups, §1](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1985-1993/M_88_51/M_88_51_web.pdf#page=5)
describe cochains modulo functions locally zero at the diagonal. We use integer
coefficients and the unaugmented convention. We only need the coboundary
test, applied to representatives in fixed degree.
-/

@[expose] public section

noncomputable section

namespace AlexanderSpanier

open Set Topology

/-- Arity k corresponds to degree k − 1. Arity zero is a dummy domain
whose differential is zero, so the convention works also in degree zero. -/
abbrev Cochain (X : Type*) (k : ℕ) := (Fin k → X) → ℤ

variable {X Y : Type*} {n : ℕ}

def δ (a : Cochain X n) : Cochain X (n + 1) := fun v ↦
  if n = 0 then 0 else ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * a (v ∘ i.succAbove)

theorem δ_add (a b : Cochain X n) : δ (a + b) = δ a + δ b := by
  funext v
  by_cases h : n = 0 <;> simp [δ, h, mul_add, Finset.sum_add_distrib]

theorem δ_sub (a b : Cochain X n) : δ (a - b) = δ a - δ b := by
  funext v
  by_cases h : n = 0 <;> simp [δ, h, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem δ_zero : δ (0 : Cochain X n) = 0 := by
  funext v
  simp [δ]

def pull (f : X → Y) (a : Cochain Y n) : Cochain X n := fun v ↦ a (f ∘ v)

theorem δ_pull (f : X → Y) (a : Cochain Y n) : δ (pull f a) = pull f (δ a) := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Equality of germs along the diagonal. -/
def Agree (a b : Cochain X n) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∀ v : Fin n → X, (∀ i, v i ∈ U) → a v = b v

/-- A top cochain represents zero if it agrees locally with a coboundary. -/
def Exact (a : Cochain X (n + 1)) : Prop := ∃ b : Cochain X n, Agree a (δ b)

variable {a b : Cochain X (n + 1)}

theorem exact_zero : Exact (0 : Cochain X (n + 1)) := by
  refine ⟨0, ?_⟩
  rw [δ_zero]
  exact fun x ↦ ⟨univ, Filter.univ_mem, fun _ _ ↦ rfl⟩

theorem Exact.add (ha : Exact a) (hb : Exact b) : Exact (a + b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u + v, ?_⟩
  rw [δ_add]
  intro x
  obtain ⟨U, hx, hU⟩ := hu x
  obtain ⟨V, hy, hV⟩ := hv x
  exact ⟨U ∩ V, Filter.inter_mem hx hy, fun t ht ↦ congrArg₂ (· + ·)
    (hU t fun i ↦ (ht i).1) (hV t fun i ↦ (ht i).2)⟩

theorem Exact.sub (ha : Exact a) (hb : Exact b) : Exact (a - b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u - v, ?_⟩
  rw [δ_sub]
  intro x
  obtain ⟨U, hx, hU⟩ := hu x
  obtain ⟨V, hy, hV⟩ := hv x
  exact ⟨U ∩ V, Filter.inter_mem hx hy, fun t ht ↦ congrArg₂ (· - ·)
    (hU t fun i ↦ (ht i).1) (hV t fun i ↦ (ht i).2)⟩

theorem exact_iff_of_sub (h : Exact (a - b)) : Exact a ↔ Exact b :=
  ⟨fun ha ↦ by simpa using ha.sub h, fun hb ↦ by simpa using h.add hb⟩

theorem exact_sum {ι : Type*} (s : Finset ι) (f : ι → Cochain X (n + 1))
    (h : ∀ i ∈ s, Exact (f i)) : Exact (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (exact_zero (X := X) (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem Exact.pullback {f : Y → X} (hf : Continuous f) (ha : Exact a) : Exact (pull f a) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨pull f u, fun y ↦ ?_⟩
  obtain ⟨U, hy, ht⟩ := hu (f y)
  exact ⟨f ⁻¹' U, hf.continuousAt hy, fun v hv ↦ ht (f ∘ v) hv⟩

/-- The representative vanishes unless all vertices lie in a fixed compact subset of U. -/
def Supported (U : Set X) (a : Cochain X n) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ v, a v ≠ 0 → ∀ i, v i ∈ K

/-- Coboundary with a primitive supported in U. -/
def ExactIn (U : Set X) (a : Cochain X (n + 1)) : Prop :=
  ∃ b : Cochain X n, Supported U b ∧ Agree a (δ b)

open Classical in
/-- Select a part of a cochain according to its first vertex. -/
def cut (P : X → Prop) (a : Cochain X n) : Cochain X n :=
  fun v ↦ if h : 0 < n then if P (v ⟨0, h⟩) then a v else 0 else 0

open Classical in
omit [TopologicalSpace X] in
theorem cut_apply (P : X → Prop) (v : Fin (n + 1) → X) :
    cut P a v = if P (v 0) then a v else 0 := by
  simp [cut]
  rfl

omit [TopologicalSpace X] in
theorem cut_sub (P : X → Prop) : cut P (a - b) = cut P a - cut P b := by
  classical
  ext v
  by_cases h : P (v 0) <;> simp [cut_apply, h]

end AlexanderSpanier
