/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Brouwer's characterisation by clopen partitions

**Source.** Saúl Rodríguez,
[slides 4–5](https://math.osu.edu/sites/default/files/2023-06/what_is_a_cantor_space_0.pdf#page=4).
We implement the binary splitting argument using countably many separating clopen tests.
A parallel Lean statement is
Topology by Example,
[brouwer_cantorSet](https://topologybyexample.com/lean/Theorems/ExistingCharacterisations.html).
-/

public section

open Set TopologicalSpace Topology

namespace CantorCoding

variable {X : Type*} [TopologicalSpace X]

/-- Both answers to the question occur in the cell. -/
private def Splits (U : Clopens X) (p : X → Bool) : Prop :=
  ∀ b, ∃ x ∈ U, p x = b

/-- Choose a splitting question whose answers determine the scheduled test in the cell. -/
private theorem split [TotallySeparatedSpace X] [PerfectSpace X] (U : Clopens X) (p : X → Bool)
    (hp : Continuous p) :
    ∃ q : X → Bool, Continuous q ∧ ((U : Set X).Nonempty → Splits U q) ∧
      ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y := by
  by_cases h : Splits U p
  · exact ⟨p, hp, fun _ ↦ h, fun _ _ _ _ e ↦ e⟩
  by_cases hu : (U : Set X).Nonempty
  · obtain ⟨x, hx⟩ := hu
    obtain ⟨y, ⟨hy, _⟩, hyx⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect x
      (mem_univ x) U (U.isClopen'.isOpen.mem_nhds hx)
    obtain ⟨A, ha, hyA, hxA⟩ := exists_isClopen_of_totally_separated hyx
    refine ⟨A.boolIndicator, (continuous_boolIndicator_iff_isClopen _).mpr ha, ?_, ?_⟩
    · intro _ b
      cases b
      · exact ⟨x, hx, (A.notMem_iff_boolIndicator _).mp hxA⟩
      · exact ⟨y, hy, (A.mem_iff_boolIndicator _).mp hyA⟩
    · intro a ha b hb _
      by_contra he
      apply h
      intro t
      by_cases ht : p a = t
      · exact ⟨a, ha, ht⟩
      · exact ⟨b, hb, by cases t <;> cases h₁ : p a <;> cases h₂ : p b <;> simp_all⟩
  · exact ⟨p, hp, fun h ↦ (hu h).elim, fun _ _ _ _ e ↦ e⟩

variable (q : ℕ → Clopens X → X → Bool) (hq : ∀ n U, Continuous (q n U))

/-- The cell through a point after its first n answers. -/
private def cell (x : X) : ℕ → Clopens X
  | 0 => ⊤
  | n + 1 =>
    let U := cell x n
    ⟨(U : Set X) ∩ q n U ⁻¹' {q n U x},
      U.isClopen'.inter ((isClopen_discrete _).preimage (hq n U))⟩

private def code (x : X) (n : ℕ) := q n (cell q hq x n) x

private theorem mem_cell (x : X) (n : ℕ) : x ∈ cell q hq x n := by
  induction n with
  | zero => exact mem_univ _
  | succ _ ih => exact ⟨ih, rfl⟩

private theorem cell_eq {x y : X} {n : ℕ} (h : y ∈ cell q hq x n) :
    cell q hq y n = cell q hq x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : q n (cell q hq x n) y = q n (cell q hq x n) x := h.2
    simp only [cell, ih h.1, he]

private theorem mem_cell_iff (x y : X) (n : ℕ) :
    y ∈ cell q hq x n ↔ ∀ i < n, code q hq y i = code q hq x i := by
  induction n with
  | zero => exact iff_of_true (mem_univ _) (by simp)
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    change (y ∈ cell q hq x n ∧ q n (cell q hq x n) y = q n (cell q hq x n) x) ↔ _
    apply and_congr_right
    intro h
    rw [code, code, cell_eq q hq h]

private theorem continuous_code : Continuous (code q hq) := by
  apply continuous_pi
  intro n
  apply continuous_def.mpr
  intro U _
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [(cell q hq x (n + 1)).isClopen'.isOpen.mem_nhds
    (mem_cell q hq x (n + 1))] with y hy
  change code q hq y n ∈ U
  rw [(mem_cell_iff q hq x y _).mp hy n (Nat.lt_succ_self n)]
  exact hx

private theorem surjective_code [Nonempty X] [CompactSpace X]
    (hs : ∀ n (U : Clopens X), (U : Set X).Nonempty → Splits U (q n U)) :
    Function.Surjective (code q hq) := by
  intro b
  let S (n : ℕ) := {x | ∀ i < n, code q hq x i = b i}
  have hex (n : ℕ) : (S n).Nonempty := by
    induction n with
    | zero => exact ⟨Classical.arbitrary X, by simp [S]⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, he⟩ := hs n (cell q hq x n) ⟨x, mem_cell q hq x n⟩ (b n)
      refine ⟨y, Nat.forall_lt_succ_right.mpr ⟨fun i hi ↦ ?_, ?_⟩⟩
      · exact ((mem_cell_iff q hq x y _).mp hy i hi).trans (hx i hi)
      · rw [code, cell_eq q hq hy]
        exact he
  have hclosed (n : ℕ) : IsClosed (S n) := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply i).comp (continuous_code q hq)) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun _ _ hx i hi ↦ hx i (Nat.lt_succ_of_lt hi)) hex (hclosed 0).isCompact hclosed
  exact ⟨x, funext fun i ↦ mem_iInter.mp hx (i + 1) i (Nat.lt_succ_self i)⟩

/-- Brouwer's characterisation in terms of total separation and second countability. -/
theorem nonempty_homeomorph [CompactSpace X] [TotallySeparatedSpace X]
    [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] :
    Nonempty (X ≃ₜ (ℕ → Bool)) := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨C, hC⟩ := exists_surjective_nat (Clopens X)
  let p (n : ℕ) := (C n : Set X).boolIndicator
  have hp (n : ℕ) : Continuous (p n) :=
    (continuous_boolIndicator_iff_isClopen _).mpr (C n).isClopen'
  choose q hq hs hd using fun n U ↦ split U (p n) (hp n)
  have hi : Function.Injective (code q hq) := by
    intro x y he
    by_contra h
    obtain ⟨A, ha, hx, hy⟩ := exists_isClopen_of_totally_separated h
    obtain ⟨n, hn⟩ := hC ⟨A, ha⟩
    have hm := (mem_cell_iff q hq x y n).mpr fun i _ ↦ congrFun he.symm i
    have heq := congrFun he n
    simp only [code, cell_eq q hq hm] at heq
    have hxy := hd n _ x (mem_cell q hq x n) y hm heq
    simp only [p, hn] at hxy
    exact (by decide : true ≠ false) (((A.mem_iff_boolIndicator _).mp hx).symm.trans
      (hxy.trans ((A.notMem_iff_boolIndicator _).mp hy)))
  let e := Equiv.ofBijective _ ⟨hi, surjective_code q hq hs⟩
  have hc : Continuous e := continuous_code q hq
  exact ⟨e.toHomeomorphOfContinuousClosed hc hc.isClosedMap⟩

end CantorCoding
