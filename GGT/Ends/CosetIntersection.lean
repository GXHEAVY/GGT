/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.CoarseMeet
public import GGT.Ends.SubgroupLimit
public import GGT.Ends.Cayley

/-!
# A finite family of cosets and its coarse intersection

**Sources.** Mosher, Sageev and Whyte,
[Lemma 2.2](https://arxiv.org/pdf/math/0405237#page=16),
give the subgroup case. Abbott and Martínez-Pedroza,
[Lemmas 4.4 and 4.5](https://arxiv.org/pdf/2404.16628#page=15),
use the intersection of the conjugates for left cosets.
Here we pass from the binary estimate to finite families by induction.
-/

@[expose] public section

open SimpleGraph Set
open scoped Pointwise

namespace Group.Generators

variable {G ι I : Type*} [Group G] (P : Generators G ι) [Finite ι]
    {X : Set G}

theorem coarselyContained_inf {H K : Subgroup G}
    (h : (mulCayley (range P.val)).CoarselyContained X H)
    (k : (mulCayley (range P.val)).CoarselyContained X K) :
    (mulCayley (range P.val)).CoarselyContained X (↑(H ⊓ K) : Set G) := by
  obtain ⟨Q, hq⟩ := h
  obtain ⟨R, hr⟩ := k
  obtain ⟨B, hb⟩ := P.near_inf H K Q R
  refine ⟨B, fun x hx ↦ ?_⟩
  obtain ⟨t, ht, hd⟩ := hb x (hq x hx) (hr x hx)
  exact ⟨t, ht, dist_comm.trans_le hd⟩

theorem subgroup_coarseIntersection [Finite I] (H : I → Subgroup G) :
    (mulCayley (range P.val)).IsCoarseIntersection (fun i ↦ (H i : Set G))
      (↑(⨅ i, H i) : Set G) := by
  classical
  intro S
  constructor
  · exact fun h i ↦ h.trans (.of_subset (show (↑(⨅ i, H i) : Set G) ⊆ H i from
      iInf_le H i)) P.mulCayley_connected
  intro h
  have aux (s : Finset I) : (mulCayley (range P.val)).CoarselyContained S
      (↑(⨅ i ∈ s, H i) : Set G) := by
    induction s using Finset.induction_on with
    | empty =>
      apply CoarselyContained.of_subset
      simp
    | @insert i s _ ih =>
      rw [Finset.iInf_insert]
      exact P.coarselyContained_inf (h i) ih
  let := Fintype.ofFinite I
  simpa using aux Finset.univ

omit [Finite ι] in
theorem coset_coarselyEqual (g : G) (H : Subgroup G) :
    (mulCayley (range P.val)).CoarselyEqual (g • (H : Set G))
      (↑(MulAut.conj g • H) : Set G) := by
  constructor
  · refine ⟨P.wordLength g⁻¹, fun x hx ↦ ⟨x * g⁻¹, ?_, ?_⟩⟩
    · apply Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
      have he := (mem_leftCoset_iff g).mp hx
      simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using he
    rw [P.mulCayley_dist, inv_mul_cancel_left]
  · refine ⟨P.wordLength g, fun x hx ↦ ⟨x * g, ?_, ?_⟩⟩
    · apply (mem_leftCoset_iff g).mpr
      have he := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
      simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using he
    rw [P.mulCayley_dist, inv_mul_cancel_left]

theorem coset_coarseIntersection [Finite I] (g : I → G) (H : I → Subgroup G) :
    (mulCayley (range P.val)).IsCoarseIntersection (fun i ↦ g i • (H i : Set G))
      (↑(⨅ i, MulAut.conj (g i) • H i) : Set G) := by
  intro S
  rw [P.subgroup_coarseIntersection (fun i ↦ MulAut.conj (g i) • H i) S]
  exact forall_congr' fun i ↦
    ⟨fun h ↦ h.trans (P.coset_coarselyEqual _ _).2 P.mulCayley_connected,
      fun h ↦ h.trans (P.coset_coarselyEqual _ _).1 P.mulCayley_connected⟩

end Group.Generators
