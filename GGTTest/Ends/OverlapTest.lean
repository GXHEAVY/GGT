/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.CosetGeometry
import GGT.Ends.MatchFibres
import GGT.Metric.Prod

/-!
# Matching all heights with one horizontal copy

**Source.** Compare the uniform Hausdorff bound in Abbott and Martínez-Pedroza,
[Definition 2.4](https://arxiv.org/pdf/2404.16628#page=7).
Here a separate bound at each height suffices for q-normality.
For the intrinsic comparison with a single coset see Martínez-Pedroza and
Sánchez Saldaña, [Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8).
For reducibility compare Abbott and Martínez-Pedroza,
[Theorem 3.9](https://arxiv.org/pdf/2404.16628#page=11).
-/

open SimpleGraph Set
open scoped Pointwise

set_option linter.privateModule false

namespace OverlapTest

variable {G H ι κ : Type*} [Group G] [Group H] (P : Group.Generators G ι)
    (Q : Group.Generators H κ) (A : Subgroup G)

def axis (x : G) : G × H := (x, 1)

theorem embedding :
    let := P.mulCayley_connected.vertexMetric
    let := (P.prod Q).mulCayley_connected.vertexMetric
    Metric.QuasiIsometricEmbedding (axis (G := G) (H := H)) := by
  let := P.mulCayley_connected.vertexMetric
  let := (P.prod Q).mulCayley_connected.vertexMetric
  have he (x y : G) : Dist.dist (axis (H := H) x) (axis y) = Dist.dist x y := by
    change ((mulCayley (range (P.prod Q).val)).dist (axis x) (axis y) : ℝ) =
      (mulCayley (range P.val)).dist x y
    rw [(P.prod Q).mulCayley_dist, P.mulCayley_dist, P.wordLength_prod]
    simp [axis]
  exact ⟨1, 0, le_rfl, le_rfl, by simp [he]⟩

theorem matched (x : G) (y : H) :
    (P.prod Q).MatchesCosets axis A (A.prod ⊥) x (x, y) := by
  constructor
  · refine ⟨Q.wordLength y, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(u, y), ?_, ?_⟩
    · rw [mem_leftCoset_iff] at hu ⊢
      exact ⟨hu, show y⁻¹ * y = 1 from inv_mul_cancel _⟩
    rw [(P.prod Q).mulCayley_dist, P.wordLength_prod]
    simp [axis]
  · refine ⟨Q.wordLength y, ?_⟩
    rintro ⟨u, v⟩ hv
    rw [mem_leftCoset_iff] at hv
    have h : y⁻¹ * v = 1 := hv.2
    have hvy : v = y := (inv_mul_eq_one.mp h).symm
    subst v
    refine ⟨_, mem_image_of_mem axis ((mem_leftCoset_iff x).mpr hv.1), ?_⟩
    rw [(P.prod Q).mulCayley_dist, P.wordLength_prod]
    simp [axis, Q.wordLength_inv]

include P Q in
example [Finite ι] [Finite κ] : A.IsQNormal ↔ (A.prod (⊥ : Subgroup H)).IsQNormal := by
  exact P.qNormal_iff_of_matches (P.prod Q) (embedding P Q)
    (fun x ↦ ⟨(x, 1), matched P Q A x 1⟩) (fun y ↦ ⟨y.1, matched P Q A y.1 y.2⟩)

include P Q in
example [Finite ι] [Finite κ] (x : G) (y : H) :
    Group.OneEnded A ↔ Group.OneEnded (A.prod (⊥ : Subgroup H)) :=
  P.oneEnded_iff_of_coset_match (P.prod Q) (embedding P Q) (matched P Q A x y)

include P Q in
example [Finite ι] [Finite κ] (h : Group.OneEnded A) (hn : A.IsQNormal) :
    Group.OneEnded (G × H) :=
  P.oneEnded_of_coset_matches (P.prod Q) (embedding P Q)
    (fun x ↦ ⟨(x, 1), matched P Q A x 1⟩) (fun y ↦ ⟨y.1, matched P Q A y.1 y.2⟩) h hn

theorem unbounded [Finite κ] [Infinite H] (n : ℕ) :
    ∃ y : H, ∀ x : G, n < (mulCayley (range (P.prod Q).val)).dist (axis x) (1, y) := by
  obtain ⟨y, hy⟩ := (Q.finite_wordBall n).exists_notMem
  refine ⟨y, fun x ↦ ?_⟩
  rw [(P.prod Q).mulCayley_dist, P.wordLength_prod]
  have he : n < Q.wordLength y := Nat.lt_of_not_ge hy
  simpa [axis] using he.trans_le (Nat.le_add_left _ (P.wordLength x⁻¹))

example [Finite G] : ¬ A.IsQNormal := by
  intro h
  have : Infinite A := h.1
  exact _root_.not_finite A

open Subgroup Subgroup.Commensurable

def aligned (x : G) (y : G × H) : Prop := x = y.1

theorem aligned_match ⦃x : G⦄ ⦃y : G × H⦄ (h : aligned x y) :
    (P.prod Q).MatchesCosets axis A (A.prod ⊥) x y := by
  rw [show x = y.1 from h]
  exact matched P Q A y.1 y.2

theorem many_heights [Infinite H] :
    (A.cosetPartners (A.prod (⊥ : Subgroup H)) aligned ↑(1 : G)).Infinite := by
  let j (y : H) : (G × H) ⧸ A.prod ⊥ := ↑((1, y) : G × H)
  have hj : Function.Injective j := by
    intro y z h
    exact inv_mul_eq_one.mp (show y⁻¹ * z = 1 from (QuotientGroup.eq.mp h).2)
  refine (Set.infinite_range_of_injective hj).mono ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨1, (1, y), rfl, rfl, rfl⟩

include P Q in
theorem product_index [Finite ι] [Finite κ] :
    (A.prod (⊥ : Subgroup H)).IsFiniteRelIndex (commensurator (A.prod ⊥)) ↔
      A.IsFiniteRelIndex (commensurator A) ∧ Finite H := by
  have he := embedding P Q
  have hm := aligned_match P Q A
  have hr : ∀ q, ∃ p, q ∈ A.cosetPartners (A.prod (⊥ : Subgroup H)) aligned p :=
    fun q ↦ ⟨↑q.out.1, q.out.1, q.out, rfl, Quotient.out_eq q, rfl⟩
  have hl : ∀ p, ∃ q, p ∈ (A.prod (⊥ : Subgroup H)).cosetPartners A (flip aligned) q :=
    fun p ↦ ⟨↑((p.out, 1) : G × H), (p.out, 1), p.out, rfl, Quotient.out_eq p, rfl⟩
  constructor
  · intro hb
    have ha : A.IsFiniteRelIndex (commensurator A) := by
      apply (P.source_index_iff_coset_bound (P.prod Q) he hm hl hb).mpr
      rintro ⟨a, b⟩
      refine ⟨Q.wordLength b, ?_⟩
      rintro x ⟨u, v⟩ h hx
      rw [mem_leftCoset_iff] at hx
      refine ⟨a, (mem_leftCoset_iff x).mpr ?_, ?_⟩
      · rw [show x = u from h]
        exact hx.1
      rw [(P.prod Q).mulCayley_dist, P.wordLength_prod]
      simp [axis]
    refine ⟨ha, ?_⟩
    by_contra! hinf
    exact many_heights A
      ((P.target_index_iff_finite_partners (P.prod Q) he hm hr ha).mp hb _)
  rintro ⟨ha, hf⟩
  apply (P.target_index_iff_image_bound (P.prod Q) he hm hr ha).mpr
  obtain ⟨n, hn⟩ := (finite_range Q.wordLength).bddAbove
  intro a
  refine ⟨n, ?_⟩
  rintro x ⟨u, v⟩ h hx
  refine ⟨(a, v), ?_, ?_⟩
  · rw [mem_leftCoset_iff] at hx ⊢
    rw [show x = u from h] at hx
    exact ⟨hx, show v⁻¹ * v = 1 from inv_mul_cancel _⟩
  rw [(P.prod Q).mulCayley_dist, P.wordLength_prod]
  simpa [axis] using (show Q.wordLength v ≤ n from hn (mem_range_self v))

include P Q in
example [Finite ι] [Finite κ] [Infinite H] :
    (⊤ : Subgroup G).IsFiniteRelIndex (commensurator ⊤) ∧
      ¬((⊤ : Subgroup G).prod (⊥ : Subgroup H)).IsFiniteRelIndex
        (commensurator ((⊤ : Subgroup G).prod (⊥ : Subgroup H))) := by
  rw [product_index P Q]
  refine ⟨?_, fun h ↦ @_root_.not_finite H inferInstance h.2⟩
  rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_top_left]
  exact one_ne_zero

end OverlapTest
