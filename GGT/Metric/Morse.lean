/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Detour
import Mathlib.Tactic.Linarith

/-!
# Stability of quasi-geodesics in a graph

**Sources.** Gouëzel,
[The Morse–Gromov theorem](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=68)
and Hensel, Przytycki and Webb,
[Proposition 4.2](https://arxiv.org/pdf/1301.5577#page=4).
We use the subdivision argument on a short section around the vertex of
interest. This yields a bound independent of the length of the chain.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {C A n k R : ℕ} {f : ℕ → V} {x y z : V}

/-- A finite sequence indexed from zero through n with bounded steps and
an affine upper bound on elapsed time in terms of distance. Values after n
are irrelevant. One common constant controls both inequalities. -/
structure IsQuasiGeodesic (D : SimpleGraph V) (A n : ℕ) (f : ℕ → V) : Prop where
  step : ∀ i, i < n → D.dist (f i) (f (i + 1)) ≤ A
  time : ∀ i j, i ≤ n → j ≤ n → i ≤ j + A * (D.dist (f i) (f j) + 1)

namespace Connected

variable (c : D.Connected)
include c

/-- Moving one endpoint of a side affects its far portion by at most C. -/
theorem near_interval_of_move (h : D.HasThinTriangles C) (hz : z ∈ D.vertexInterval x y)
    {u : V} (he : x = u ∨ D.dist x u + C < D.dist x z) :
    ∃ v ∈ D.vertexInterval u y, D.dist z v ≤ C := by
  rcases he with rfl | hd
  · exact ⟨z, hz, by simp⟩
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x u
  obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist y u
  obtain ⟨v, hv, hvz⟩ := h hz hp hq
  rcases hv with hv | hv
  · have hi := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp hv)
    have ht := c.dist_triangle (u := x) (v := v) (w := z)
    rw [dist_comm (u := v) (v := z)] at ht
    omega
  · rw [vertexInterval_comm]
    exact ⟨v, c.mem_vertexInterval_of_shortest hq hv, hvz⟩

private theorem cut_side (x z : V) (r : ℕ) :
    ∃ a ∈ D.vertexInterval x z, D.dist a z ≤ r ∧ (a = x ∨ D.dist a z = r) := by
  by_cases hx : D.dist x z ≤ r
  · exact ⟨x, c.mem_vertexInterval.mpr (by simp), hx, Or.inl rfl⟩
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist z x
  rw [dist_comm] at hx
  have he := c.dist_getVert_of_shortest hp (lt_of_not_ge hx).le
  rw [vertexInterval_comm]
  rw [dist_comm] at he
  exact ⟨_, c.mem_vertexInterval_of_shortest hp (p.getVert_mem_support r), he.le, Or.inr he⟩

private theorem cut_between (hz : z ∈ D.vertexInterval x y)
    {a b : V} (ha : a ∈ D.vertexInterval x z) (hb : b ∈ D.vertexInterval y z) :
    z ∈ D.vertexInterval a b := by
  rw [c.mem_vertexInterval] at hz ha hb ⊢
  have h₁ := c.dist_triangle (u := x) (v := a) (w := b)
  have h₂ := c.dist_triangle (u := x) (v := b) (w := y)
  have h₃ := c.dist_triangle (u := a) (v := z) (w := b)
  rw [dist_comm (u := y) (v := z), dist_comm (u := y) (v := b),
    dist_comm (u := b) (v := z)] at hb
  omega

private theorem anchor {j : ℕ} (hj : j ≤ n)
    (hR : ∀ a ∈ D.vertexInterval (f j) z, ∃ i ≤ n, D.dist a (f i) ≤ R) (C : ℕ) :
    ∃ a ∈ D.vertexInterval (f j) z, ∃ i ≤ n,
      (a = f i ∨ D.dist a (f i) + 2 * C < D.dist a z) ∧
      D.dist z (f i) ≤ 2 * R + 2 * C + 1 := by
  obtain ⟨a, ha, hr, he⟩ := c.cut_side (f j) z (R + 2 * C + 1)
  refine ⟨a, ha, ?_⟩
  rcases he with he | he
  · refine ⟨j, hj, Or.inl he, ?_⟩
    rw [dist_comm, ← he]
    omega
  · obtain ⟨i, hi, hd⟩ := hR a ha
    refine ⟨i, hi, Or.inr (by omega), (c.dist_triangle (v := a)).trans ?_⟩
    exact (Nat.add_le_add ((dist_comm (u := z) (v := a)).trans_le hr) hd).trans (by omega)

private theorem near_subchain (h : D.HasThinTriangles C) (hf : D.IsQuasiGeodesic A n f)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hz : z ∈ D.vertexInterval (f i) (f j))
    (hlen : A * (D.dist (f i) (f j) + 1) ≤ 2 ^ k) :
    ∃ l ≤ n, D.dist z (f l) ≤ k * C + A := by
  wlog hij : i ≤ j generalizing i j
  · rw [vertexInterval_comm] at hz
    rw [dist_comm] at hlen
    exact this hj hi hz hlen (le_of_not_ge hij)
  have hm := hf.time j i hj hi
  rw [dist_comm] at hm
  obtain ⟨l, _, hl, hd⟩ := c.near_chain (k := k) (R := A) h f hij
    (by omega) (fun l _ hu ↦ (hf.step l (hu.trans_le hj)).trans (by omega)) hz
  exact ⟨l, hl.trans hj, hd⟩

/-- A bound R on the distance from the interval to the chain can be improved
using only the subdivision depth needed for a portion of length linear in R. -/
theorem improve_near_chain (h : D.HasThinTriangles C) (hf : D.IsQuasiGeodesic A n f)
    (hR : ∀ a ∈ D.vertexInterval (f 0) (f n), ∃ i ≤ n, D.dist a (f i) ≤ R)
    (hk : A * (4 * R + 4 * C + 3) ≤ 2 ^ k) (hz : z ∈ D.vertexInterval (f 0) (f n)) :
    ∃ i ≤ n, D.dist z (f i) ≤ k * C + A + 2 * C := by
  obtain ⟨a, ha, i, hi, hei, hdi⟩ := c.anchor (f := f) (R := R) (Nat.zero_le n)
    (fun _ hu ↦ hR _ (c.mem_vertexInterval_of_mem_left hz hu)) C
  have hz' := hz
  rw [vertexInterval_comm] at hz'
  obtain ⟨b, hb, j, hj, hej, hdj⟩ := c.anchor (f := f) (R := R) (le_refl n)
    (fun v hv ↦ hR v (by rw [vertexInterval_comm]; exact c.mem_vertexInterval_of_mem_left hz' hv)) C
  obtain ⟨u, hu, hzu⟩ := c.near_interval_of_move h (c.cut_between hz ha hb)
    (u := f i) (hei.imp_right (by omega))
  rw [vertexInterval_comm] at hu
  have hbz := c.dist_triangle (u := b) (v := u) (w := z)
  rw [dist_comm (u := u) (v := z)] at hbz
  obtain ⟨v, hv, huv⟩ := c.near_interval_of_move h hu (u := f j) (hej.imp_right (by omega))
  have hd := c.dist_triangle (u := f j) (v := z) (w := f i)
  rw [dist_comm (u := f j) (v := z)] at hd
  obtain ⟨l, hl, hvf⟩ := c.near_subchain (k := k) h hf hj hi hv
    ((Nat.mul_le_mul_left A (by omega)).trans hk)
  have := c.dist_triangle (u := z) (v := u) (w := v)
  have := c.dist_triangle (u := z) (v := v) (w := f l)
  exact ⟨l, hl, by omega⟩

omit c in
private theorem exists_subdivision_depth (a b : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, a * k + b ≤ 2 ^ k := by
  refine ⟨a + b + 4, fun k hk ↦ ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hsq : k * k ≤ 2 ^ k := by
    clear hk
    induction k, hk4 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      nlinarith
  exact le_trans (by nlinarith [Nat.mul_le_mul_left k hk]) hsq

/-- One direction of the Morse lemma. Every vertex on every shortest route
between the endpoints of the quasi-geodesic lies uniformly close to its image. -/
theorem exists_near_quasiGeodesic (h : D.HasThinTriangles C) (A : ℕ) :
    ∃ R : ℕ, ∀ {n : ℕ} {f : ℕ → V}, D.IsQuasiGeodesic A n f →
      ∀ z ∈ D.vertexInterval (f 0) (f n), ∃ i ≤ n, D.dist z (f i) ≤ R := by
  let r (k : ℕ) := k * C + A + 2 * C + k
  obtain ⟨K, hk⟩ := exists_subdivision_depth (A * (4 * C + 4)) (A * (16 * C + 4 * A + 7))
  refine ⟨r K, ?_⟩
  intro n f hf
  let P (k : ℕ) := ∀ z ∈ D.vertexInterval (f 0) (f n), ∃ i ≤ n, D.dist z (f i) ≤ r k
  have improve (k : ℕ) (hK : K ≤ k) (hR : P (k + 1)) : P k := by
    have hpow : A * (4 * r (k + 1) + 4 * C + 3) ≤ 2 ^ k := by
      unfold r
      linarith only [hk k hK]
    intro z hz
    obtain ⟨i, hi, hd⟩ := c.improve_near_chain h hf hR hpow hz
    exact ⟨i, hi, hd.trans (Nat.le_add_right _ _)⟩
  have descend (j : ℕ) : P (K + j) → P K := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun hj ↦ ih (improve (K + j) (Nat.le_add_right _ _) hj)
  apply descend (D.dist (f 0) (f n))
  intro z hz
  refine ⟨n, le_rfl, ?_⟩
  have he := c.mem_vertexInterval.mp hz
  unfold r
  omega

theorem dist_le_steps (hf : D.IsQuasiGeodesic A n f) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    D.dist (f i) (f j) ≤ (j - i) * A := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have he : j + 1 - i = j - i + 1 := by omega
    rw [he, Nat.succ_mul]
    exact c.dist_triangle.trans (Nat.add_le_add (ih (by omega)) (hf.step j hj))

/-- A walk tracking a quasi-geodesic from start to finish cannot skip
a long stretch of indices. No thinness assumption is needed here. -/
theorem quasiGeodesic_near_walk (hf : D.IsQuasiGeodesic A n f) (w : D.Walk (f 0) (f n))
    (hR : ∀ z ∈ w.support, ∃ j ≤ n, D.dist z (f j) ≤ R) {i : ℕ} (hi : i ≤ n) :
    ∃ z ∈ w.support, D.dist (f i) z ≤ A * (2 * R + 2) * A + R := by
  have finish (z : V) (hz : z ∈ w.support) (j : ℕ) (hj : j ≤ i)
      (hd : D.dist z (f j) ≤ R) (hu : i ≤ j + A * (2 * R + 2)) :
      ∃ z ∈ w.support, D.dist (f i) z ≤ A * (2 * R + 2) * A + R := by
    have he := c.dist_le_steps hf hj hi
    rw [dist_comm] at he hd
    exact ⟨z, hz, c.dist_triangle.trans (Nat.add_le_add
      (he.trans (Nat.mul_le_mul_right A (by omega))) hd)⟩
  have cross (l : ℕ) (hl : l ≤ w.length) (j : ℕ) (hj : j ≤ n) (hij : i ≤ j)
      (hd : D.dist (w.getVert l) (f j) ≤ R) :
      ∃ z ∈ w.support, D.dist (f i) z ≤ A * (2 * R + 2) * A + R := by
    induction l generalizing j with
    | zero =>
      rw [Walk.getVert_zero, dist_comm] at hd
      apply finish _ w.start_mem_support 0 (Nat.zero_le _) (by simp)
      exact hij.trans ((hf.time j 0 hj (Nat.zero_le _)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left A (by omega)) _))
    | succ l ih =>
      obtain ⟨m, hm, he⟩ := hR _ (w.getVert_mem_support l)
      rcases le_total i m with hle | hle
      · exact ih (by omega) m hm hle he
      have hadj := dist_eq_one_iff_adj.mpr (w.adj_getVert_succ hl)
      have ht := c.dist_triangle (u := f j) (v := w.getVert (l + 1)) (w := f m)
      have ht' := c.dist_triangle (u := w.getVert (l + 1)) (v := w.getVert l) (w := f m)
      rw [dist_comm] at hd hadj
      apply finish _ (w.getVert_mem_support l) m hle he
      exact hij.trans ((hf.time j m hj hm).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left A (by omega)) _))
  exact cross w.length le_rfl n le_rfl hi (by simp)

/-- The discrete Morse lemma in both directions, uniform in the length n
and in the chosen shortest walk between the two endpoints. -/
theorem morse (h : D.HasThinTriangles C) (A : ℕ) :
    ∃ M : ℕ, ∀ {n : ℕ} {f : ℕ → V}, D.IsQuasiGeodesic A n f →
      ∀ w : D.Walk (f 0) (f n), w.length = D.dist (f 0) (f n) →
        (∀ z ∈ w.support, ∃ i ≤ n, D.dist z (f i) ≤ M) ∧
        ∀ i ≤ n, ∃ z ∈ w.support, D.dist (f i) z ≤ M := by
  obtain ⟨R, hR⟩ := c.exists_near_quasiGeodesic h A
  refine ⟨A * (2 * R + 2) * A + R, ?_⟩
  intro n f hf w hw
  have he := fun z hz ↦ hR hf z (c.mem_vertexInterval_of_shortest hw hz)
  refine ⟨?_, fun _ hi ↦ c.quasiGeodesic_near_walk hf w he hi⟩
  intro z hz
  obtain ⟨i, hi, hd⟩ := he z hz
  exact ⟨i, hi, by omega⟩

end Connected

end SimpleGraph
