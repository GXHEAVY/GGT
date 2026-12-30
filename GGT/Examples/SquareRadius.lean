/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.SquareSlopes
public import GGT.Metric.MedianClosure
import Mathlib.Tactic.FinCases

/-!
# A sharp radius for median generation in the four-grid

**Sources.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4),
recalls the torus construction. Bandelt, Chepoi and Eppstein,
[after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10),
give the halfspace-pair test. We compute the least target-centred radius
for the square example by matching two lower bounds with one triple.
-/

@[expose] public section

open SimpleGraph IntegerGrid IntegerSlopes WallpaperP4

namespace SquareRadius

abbrev Grid := Fin 4 → ℤ

def c (t : Grid) : ℤ := t 2 - (t 0 + t 1)

def d (t : Grid) : ℤ := t 3 - (t 0 - t 1)

def depth (t : Grid) : ℕ := max (c t).natAbs (d t).natAbs

def radius (t : Grid) : ℕ := depth t + (c t).natAbs + (d t).natAbs

def sites (t : Grid) (r : ℕ) : Set Grid :=
  {p | p ∈ Set.range (coords forms) ∧ (graph _).dist t p ≤ r}

def Triple (t : Grid) (r : ℕ) : Prop :=
  ∃ x ∈ sites t r, ∃ y ∈ sites t r, ∃ z ∈ sites t r, (graph _).IsMedianVertex x y z t

theorem Triple.generated {t : Grid} {r : ℕ} (h : Triple t r) :
    (graph _).MedianClosure (sites t r) t := by
  obtain ⟨_, hx, _, hy, _, hz, hm⟩ := h
  exact .step (.base hx) (.base hy) (.base hz) hm

def rotate (x : Grid) : Grid := ![-x 1, x 0, x 3, -x 2]

theorem rotate_dist (x y : Grid) :
    (graph _).dist (rotate x) (rotate y) = (graph _).dist x y := by
  rw [(steps _).dist, (steps _).dist]
  simp [taxi, rotate, Fin.sum_univ_succ]
  omega

theorem rotate_site {t p : Grid} {r : ℕ} (hp : p ∈ sites t r) :
    rotate p ∈ sites (rotate t) r := by
  obtain ⟨⟨x, rfl⟩, hd⟩ := hp
  exact ⟨⟨(quarterTurn (Multiplicative.ofAdd x)).toAdd, coords_turn _⟩,
    by rwa [rotate_dist]⟩

theorem rotate_median {t x y z : Grid} (hm : (graph _).IsMedianVertex x y z t) :
    (graph _).IsMedianVertex (rotate x) (rotate y) (rotate z) (rotate t) := by
  simpa only [IsMedianVertex, (steps _).connected.mem_vertexInterval, rotate_dist] using
    (show (graph _).IsMedianVertex x y z t from hm)

theorem rotate_generated {t p : Grid} {r : ℕ} (h : (graph _).MedianClosure (sites t r) p) :
    (graph _).MedianClosure (sites (rotate t) r) (rotate p) := by
  induction h with
  | base hp => exact .base (rotate_site hp)
  | step _ _ _ hm ix iy iz => exact .step ix iy iz (rotate_median hm)

theorem rotate_triple {t : Grid} {r : ℕ} (h : Triple t r) : Triple (rotate t) r := by
  obtain ⟨_, hx, _, hy, _, hz, hm⟩ := h
  exact ⟨_, rotate_site hx, _, rotate_site hy, _, rotate_site hz, rotate_median hm⟩

theorem c_rotate (t : Grid) : c (rotate t) = d t := by simp [c, d, rotate]; omega

theorem d_rotate (t : Grid) : d (rotate t) = -c t := by simp [c, d, rotate]; omega

theorem depth_rotate (t : Grid) : depth (rotate t) = depth t := by
  simp [depth, c_rotate, d_rotate, max_comm]

theorem radius_rotate (t : Grid) : radius (rotate t) = radius t := by
  simp [radius, depth_rotate, c_rotate, d_rotate, Nat.add_right_comm]

theorem rotate_four (t : Grid) : rotate (rotate (rotate (rotate t))) = t := by
  funext i
  fin_cases i <;> simp [rotate]

private theorem by_rotation {P : Grid → Prop}
    (back : ∀ t, P (rotate t) → P t) (pos : ∀ t, 0 ≤ c t → 0 ≤ d t → P t)
    (t : Grid) : P t := by
  rcases le_total 0 (c t) with hc | hc <;> rcases le_total 0 (d t) with hd | hd
  · exact pos t hc hd
  · apply back
    apply back
    apply back
    apply pos <;> simp only [c_rotate, d_rotate] <;> omega
  · apply back
    apply pos <;> simp only [c_rotate, d_rotate] <;> omega
  · apply back
    apply back
    apply pos <;> simp only [c_rotate, d_rotate] <;> omega

private theorem dist_site (t : Grid) (x : Square) :
    (graph _).dist t (coords forms x) =
      (t 0 - x 0).natAbs + (t 1 - x 1).natAbs +
      (t 2 - (x 0 + x 1)).natAbs + (t 3 - (x 0 - x 1)).natAbs := by
  rw [(steps _).dist]
  simp [taxi, Fin.sum_univ_succ, coords, forms, add_assoc]

theorem depth_le (t : Grid) (x : Square) :
    depth t ≤ (graph _).dist t (coords forms x) := by
  rw [dist_site]
  unfold depth c d
  omega

theorem nearest (t : Grid) :
    IsLeast (Set.range fun x ↦ (graph _).dist t (coords forms x)) (depth t) := by
  refine ⟨?_, ?_⟩
  · apply by_rotation (P := fun u ↦ ∃ x, (graph _).dist u (coords forms x) = depth u) _ _ t
    · rintro u ⟨x, hx⟩
      have hs : coords forms x ∈ sites (rotate u) (depth u) :=
        ⟨⟨x, rfl⟩, hx.le.trans (depth_rotate u).le⟩
      have h := rotate_site (rotate_site (rotate_site hs))
      rw [rotate_four] at h
      obtain ⟨⟨y, hy⟩, hle⟩ := h
      exact ⟨y, le_antisymm (hy.symm ▸ hle) (depth_le _ _)⟩
    · intro u hc hd
      refine ⟨![u 0 + min (c u) (d u), u 1], ?_⟩
      rw [dist_site]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, depth]
      unfold c d at *
      omega
  · rintro _ ⟨x, rfl⟩
    exact depth_le t x

theorem triple (t : Grid) : Triple t (radius t) := by
  apply by_rotation (P := fun u ↦ Triple u (radius u)) _ _ t
  · intro u hu
    have h := rotate_triple (rotate_triple (rotate_triple hu))
    rwa [rotate_four, radius_rotate] at h
  intro u hc hd
  unfold c at hc
  unfold d at hd
  let p : Square := ![u 0, u 1 + c u]
  let q : Square := ![u 0, u 1 - d u]
  let r : Square := ![u 0 + max (c u) (d u), u 1]
  refine ⟨_, ⟨⟨p, rfl⟩, ?_⟩, _, ⟨⟨q, rfl⟩, ?_⟩, _, ⟨⟨r, rfl⟩, ?_⟩, ?_⟩
  · rw [dist_site]
    simp [p, radius, depth, c, d]
    omega
  · rw [dist_site]
    simp [q, radius, depth, c, d]
    omega
  · rw [dist_site]
    simp [r, radius, depth, c, d]
    omega
  · apply ((steps _).isWallMap.isMedianVertex_iff (steps _).connected).mpr
    ext ⟨i, k⟩
    fin_cases i <;>
      simp [wallMajority, axisWalls, coords, forms, p, q, r, c, d] <;> omega

private theorem lower_pos (t : Grid) {r : ℕ} (hc : 0 ≤ c t) (hd : 0 ≤ d t)
    (h : (graph _).MedianClosure (sites t r) t) : radius t ≤ r := by
  have hit (i : Fin 4) : ∃ x : Square, x 0 ≤ t 0 ∧ t i ≤ coords forms x i ∧
      (graph _).dist t (coords forms x) ≤ r := by
    have hs := WallDual.side_halfspace (steps (Fin 4)).isWallMap (steps _).connected (axisWalls t)
    obtain ⟨_, ⟨⟨x, rfl⟩, hx⟩, h0, hi⟩ :=
      h.pair (hs (0, t 0)) (hs (i, t i - 1)) Iff.rfl Iff.rfl
    change (t 0 < x 0 ↔ t 0 < t 0) at h0
    change (t i - 1 < coords forms x i ↔ t i - 1 < t i) at hi
    exact ⟨x, by omega, by omega, hx⟩
  have left : 2 * (c t).natAbs + (d t).natAbs ≤ r := by
    obtain ⟨x, hx, hi, hr⟩ := hit 2
    change t 2 ≤ x 0 + x 1 at hi
    rw [dist_site] at hr
    unfold c d at *
    omega
  have right : (c t).natAbs + 2 * (d t).natAbs ≤ r := by
    obtain ⟨x, hx, hi, hr⟩ := hit 3
    change t 3 ≤ x 0 - x 1 at hi
    rw [dist_site] at hr
    unfold c d at *
    omega
  unfold radius depth
  omega

theorem radius_le (t : Grid) {r : ℕ} :
    (graph _).MedianClosure (sites t r) t → radius t ≤ r := by
  apply by_rotation (P := fun u ↦ (graph _).MedianClosure (sites u r) u → radius u ≤ r) _ _ t
  · intro u hu h
    simpa only [radius_rotate] using hu (rotate_generated h)
  · exact fun u hc hd ↦ lower_pos u hc hd

theorem least_radius (t : Grid) :
    IsLeast {r | (graph _).MedianClosure (sites t r) t} (radius t) :=
  ⟨(triple t).generated, fun _ h ↦ radius_le t h⟩

theorem nearest_triple_iff (t : Grid) : Triple t (depth t) ↔ t ∈ Set.range (coords forms) := by
  constructor
  · intro h
    have hle := radius_le t h.generated
    unfold radius c d at hle
    refine ⟨![t 0, t 1], ?_⟩
    funext i
    fin_cases i <;> simp [coords, forms] <;> omega
  · rintro ⟨x, rfl⟩
    have h : radius (coords forms x) = depth (coords forms x) := by
      simp [radius, c, d, coords, forms]
    rw [← h]
    exact triple _

end SquareRadius
