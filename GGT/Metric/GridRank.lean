/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DiamondHeight
public import GGT.Metric.Graph
public import GGT.Growth.LatticeMetric

/-!
# Rank of the two layers

**Sources.** Eppstein, [§2, pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2),
gives the layer metric. Löh,
[Proposition 5.2.4(1)](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
and [Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141),
compares growth under embeddings and classifies lattice ranks.
We drop one coordinate and compare axial and simultaneous steps.
-/

@[expose] public section

open SimpleGraph

theorem SimpleGraph.Iso.vertex_quasiIsometry {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} (e : G ≃g H) (c : G.Connected) (d : H.Connected) :
    let := c.vertexMetric.toPseudoMetricSpace
    let := d.vertexMetric.toPseudoMetricSpace
    Metric.QuasiIsometry e := by
  intro _ _
  refine ⟨⟨1, 0, le_rfl, le_rfl, fun x y ↦ ?_⟩, 0, le_rfl, fun y ↦ ?_⟩
  · have he : Dist.dist (e x) (e y) = Dist.dist x y := by
      exact congrArg Nat.cast (e.dist_eq x y)
    simp [he]
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, by simp⟩

namespace IntegerGrid

open IntLattice Multiplicative

variable {n : ℕ}

theorem cube_bounds (x y : Lattice n) :
    (cube n).wordLength (x⁻¹ * y) ≤ taxi x.toAdd y.toAdd ∧
    taxi x.toAdd y.toAdd ≤ n * (cube n).wordLength (x⁻¹ * y) := by
  let r := (cube n).wordLength (x⁻¹ * y)
  constructor
  · apply (cube_wordLength_le_iff _ _).mpr
    intro i
    have h : (x.toAdd i - y.toAdd i).natAbs ≤ taxi x.toAdd y.toAdd :=
      Finset.single_le_sum (f := fun j ↦ (x.toAdd j - y.toAdd j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    change _ ≤ -x.toAdd i + y.toAdd i ∧ -x.toAdd i + y.toAdd i ≤ _
    omega
  · calc
      _ ≤ ∑ _i : Fin n, r := by
        apply Finset.sum_le_sum
        intro i _
        have h := (cube_wordLength_le_iff (x⁻¹ * y) r).mp le_rfl i
        change -(r : ℤ) ≤ -x.toAdd i + y.toAdd i ∧ -x.toAdd i + y.toAdd i ≤ (r : ℤ) at h
        omega
      _ = _ := by simp [r]

theorem lattice_grid (n : ℕ) :
    @Metric.QuasiIsometry _ _ (cube n).normedGroup.toMetricSpace.toPseudoMetricSpace
      (steps (Fin n)).connected.vertexMetric.toPseudoMetricSpace
      (fun x : Lattice n ↦ x.toAdd) := by
  refine ⟨⟨(n : ℝ) + 1, 0, by simp, le_rfl, fun x y ↦ ?_⟩, 0, le_rfl, ?_⟩
  · let r := (cube n).wordLength (x⁻¹ * y)
    let d := (graph _).dist x.toAdd y.toAdd
    change (d : ℝ) ≤ _ * (r : ℝ) + 0 ∧ (r : ℝ) ≤ _ * (d : ℝ) + 0
    rw [add_zero, add_zero]
    have he : d = taxi x.toAdd y.toAdd := (steps _).dist _ _
    obtain ⟨h, k⟩ := cube_bounds x y
    rw [← he] at h k
    change r ≤ d at h
    change d ≤ n * r at k
    exact_mod_cast And.intro (k.trans (Nat.mul_le_mul_right r (Nat.le_succ n)))
      (h.trans (Nat.le_mul_of_pos_left d (Nat.succ_pos n)))
  · intro x
    refine ⟨ofAdd x, ?_⟩
    change ((graph _).dist x x : ℝ) ≤ 0
    simp

def drop (x : layers (Fin (n + 1))) (i : Fin n) := x.val i.succ

theorem drop_surjective : Function.Surjective (drop (n := n)) := by
  intro y
  refine ⟨⟨Fin.cons (-height y) y, Or.inl ?_⟩, ?_⟩
  · simp [Fin.sum_univ_succ, height]
  · funext i
    simp [drop]

theorem drop_bounds (x y : layers (Fin (n + 1))) :
    (graph _).dist (drop x) (drop y) ≤ (diamond _).dist x y ∧
    (diamond _).dist x y ≤ 2 * (graph _).dist (drop x) (drop y) + 1 := by
  have hx : x.val 0 + height (drop x) = 0 ∨ x.val 0 + height (drop x) = 1 := by
    simpa only [layers, Set.mem_ofPred_eq, Fin.sum_univ_succ, height, drop] using x.property
  have hy : y.val 0 + height (drop y) = 0 ∨ y.val 0 + height (drop y) = 1 := by
    simpa only [layers, Set.mem_ofPred_eq, Fin.sum_univ_succ, height, drop] using y.property
  have hd : (diamond _).dist x y = (x.val 0 - y.val 0).natAbs +
      (graph _).dist (drop x) (drop y) := by
    rw [(diamond_steps _).dist, (steps _).dist]
    simp only [taxi, Fin.sum_univ_succ, drop, id_eq]
  have := height_bound (drop x) (drop y)
  omega

theorem drop_quasi (n : ℕ) :
    let := (diamond_steps (Fin (n + 1))).connected.vertexMetric.toPseudoMetricSpace
    let := (steps (Fin n)).connected.vertexMetric.toPseudoMetricSpace
    Metric.QuasiIsometry (drop (n := n)) := by
  intro _ _
  refine ⟨⟨2, 1, by norm_num, by norm_num, fun x y ↦ ?_⟩, 0, le_rfl, ?_⟩
  · let a := (graph _).dist (drop x) (drop y)
    let b := (diamond _).dist x y
    change (a : ℝ) ≤ 2 * b + 1 ∧ (b : ℝ) ≤ 2 * a + 1
    have h : a ≤ b ∧ b ≤ 2 * a + 1 := drop_bounds x y
    exact_mod_cast (show a ≤ 2 * b + 1 ∧ b ≤ 2 * a + 1 by omega)
  · intro y
    obtain ⟨x, rfl⟩ := drop_surjective y
    refine ⟨x, ?_⟩
    simp

theorem grid_embeds_diamond_iff (m n : ℕ) :
    let := (steps (Fin m)).connected.vertexMetric.toPseudoMetricSpace
    let := (diamond_steps (Fin (n + 1))).connected.vertexMetric.toPseudoMetricSpace
    (∃ f : (Fin m → ℤ) → layers (Fin (n + 1)), Metric.QuasiIsometricEmbedding f) ↔ m ≤ n := by
  intro _ _
  let := (steps (Fin n)).connected.vertexMetric.toPseudoMetricSpace
  let := (cube m).normedGroup.toPseudoMetricSpace
  let := (cube n).normedGroup.toPseudoMetricSpace
  have hd := drop_quasi n
  have hm := lattice_grid m
  have hn := lattice_grid n
  rw [← exists_quasiIsometricEmbedding_iff (cube m) (cube n)]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨u, hu, _⟩ := hn.exists_quasiInverse
    exact ⟨_, hu.1.comp (hd.1.comp (hf.comp hm.1))⟩
  · rintro ⟨f, hf⟩
    obtain ⟨u, hu, _⟩ := hm.exists_quasiInverse
    obtain ⟨v, hv, _⟩ := Metric.QuasiIsometry.exists_quasiInverse hd
    unfold Group.Generators.IsQuasiIsometricEmbedding at hf
    exact ⟨_, hv.1.comp (hn.1.comp (Metric.QuasiIsometricEmbedding.comp hf hu.1))⟩

theorem no_embedding (n : ℕ) :
    let := (steps (Fin (n + 1))).connected.vertexMetric.toPseudoMetricSpace
    let := (diamond_steps (Fin (n + 1))).connected.vertexMetric.toPseudoMetricSpace
    ¬ ∃ f : (Fin (n + 1) → ℤ) → layers (Fin (n + 1)), Metric.QuasiIsometricEmbedding f := by
  intro _ _
  exact mt (grid_embeds_diamond_iff (n + 1) n).mp (Nat.not_succ_le_self n)

end IntegerGrid
