/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Visible
public import GGT.Ends.BallMap
public import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.Linarith

/-!
# Which ball directions admit quasi-isometric rays?

**Sources.** Krön and Möller, [Definition 3.8](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9),
compare graph and path distances on a simple ray. We allow arbitrary
quasi-isometric embeddings of the natural numbers. For transport compare
[Krön, Theorem 6](https://arxiv.org/pdf/math/0010033#page=13).
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}
    {o : V} {p : W} {a : D.BallEnd o} {b : E.BallEnd p}

/-- A quasi-isometric embedding reaching each selected component eventually. -/
def BallEnd.QuasiVisible (a : D.BallEnd o) : Prop :=
  ∃ (r : ℕ → V) (C : ℕ), 0 < C ∧
    (∀ m n, m ≤ n → D.dist (r m) (r n) ≤ C * (n - m) + C ∧
      n - m ≤ C * D.dist (r m) (r n) + C) ∧
    ∀ k, ∀ᶠ n in atTop, r n ∈ (a.part k).supp

theorem BallEnd.quasiVisible_iff (c : D.Connected) :
    letI := c.vertexMetric
    a.QuasiVisible ↔ ∃ r : ℕ → V, Metric.QuasiIsometricEmbedding r ∧
      ∀ k, ∀ᶠ n in atTop, r n ∈ (a.part k).supp := by
  let := c.vertexMetric
  constructor
  · rintro ⟨r, C, hC, h, he⟩
    refine ⟨r, ⟨C, C, by exact_mod_cast hC, Nat.cast_nonneg _, fun i j ↦ ?_⟩, he⟩
    wlog hij : i ≤ j generalizing i j
    · rw [_root_.dist_comm i j, _root_.dist_comm (r i) (r j)]
      exact this j i (by omega)
    rw [Nat.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),
      neg_sub, ← Nat.cast_sub hij]
    change (D.dist (r i) (r j) : ℝ) ≤ C * ((j - i : ℕ) : ℝ) + C ∧
      ((j - i : ℕ) : ℝ) ≤ C * (D.dist (r i) (r j) : ℝ) + C
    exact_mod_cast h i j hij
  · rintro ⟨r, hr, he⟩
    obtain ⟨C, hC, h⟩ := hr.nat_bounds
    refine ⟨r, C, hC, fun i j hij ↦ ?_, he⟩
    have hu := h i j
    rw [Nat.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),
      neg_sub, ← Nat.cast_sub hij] at hu
    change (D.dist (r i) (r j) : ℝ) ≤ C * ((j - i : ℕ) : ℝ) + C ∧
      ((j - i : ℕ) : ℝ) ≤ C * (D.dist (r i) (r j) : ℝ) + C at hu
    exact_mod_cast hu

theorem BallEnd.Visible.quasiVisible (h : a.Visible) (c : D.Connected) : a.QuasiVisible := by
  obtain ⟨r, _, ha, hd, he⟩ := h
  refine ⟨r, 1, Nat.one_pos, fun i j hij ↦ ?_, he⟩
  have hl := c.dist_triangle (u := o) (v := r i) (w := r j)
  rw [hd, hd] at hl
  have hu : D.dist (r i) (r j) ≤ j - i := by
    clear hl
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have ht := c.dist_triangle (u := r i) (v := r j) (w := r (j + 1))
      rw [dist_eq_one_iff_adj.mpr (ha j)] at ht
      omega
  omega

variable {f : V → W}

theorem MapsBallEnd.quasiVisible (h : MapsBallEnd f a b) (c : D.Connected) (t : E.Connected)
    (hf : let := c.vertexMetric; let := t.vertexMetric; Metric.QuasiIsometricEmbedding f)
    (ha : a.QuasiVisible) : b.QuasiVisible := by
  let := c.vertexMetric
  let := t.vertexMetric
  obtain ⟨r, hr, he⟩ := (BallEnd.quasiVisible_iff c).mp ha
  refine (BallEnd.quasiVisible_iff t).mpr ⟨f ∘ r, Metric.QuasiIsometricEmbedding.comp hf hr, ?_⟩
  intro m
  obtain ⟨k, hk⟩ := h m
  exact (he k).mono fun _ hx ↦ hk hx

theorem MapsBallEnd.quasiVisible_iff (h : MapsBallEnd f a b) (c : D.Connected) (t : E.Connected)
    (hf : let := c.vertexMetric; let := t.vertexMetric; Metric.QuasiIsometry f) :
    a.QuasiVisible ↔ b.QuasiVisible := by
  let := c.vertexMetric
  let := t.vertexMetric
  obtain ⟨g, hg, R, hR⟩ := Metric.QuasiIsometry.exists_quasiInverse hf
  obtain ⟨d, hd⟩ := t.exists_mapsBallEnd_of_embedding c o hg.1 b
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hu (x : V) : D.dist (g (f x)) x ≤ k := by
    have he : (D.dist (g (f x)) x : ℝ) ≤ k := (hR x p).1.trans hk.le
    exact_mod_cast he
  have eq := (hd.comp h).unique (c.mapsBallEnd_of_bounded hu a)
  subst d
  exact ⟨h.quasiVisible c t hf.1, hd.quasiVisible t c hg.1⟩

end SimpleGraph
