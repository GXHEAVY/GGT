/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Geodesic
public import GGT.Metric.WordComparison
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Švarc–Milnor for quasi-geodesic spaces

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111).
We keep the stated overlap set of the closed neighbourhood. A finite bound
on generator displacements suffices for the upper estimate. After proving
the result at one point of the cover we move the basepoint by finite distance.
-/

@[expose] public section

namespace Metric

open Set Group

variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]
  {c b : ℝ} {B : Set X}

/-- The closed neighbourhood in the sense of existence of a witness in the set.
No closedness or attainment of an infimum is assumed. -/
def withinDist (B : Set X) (r : ℝ) : Set X := {x | ∃ y ∈ B, dist x y ≤ r}

/-- Elements whose translate of the neighbourhood meets it. -/
def overlap (G : Type*) [Group G] [MulAction G X] (B : Set X) (r : ℝ) : Set G :=
  {g | ∃ x ∈ withinDist B r, g • x ∈ withinDist B r}

variable [IsIsometricSMul G X]

theorem mem_overlap_of_dist_le {r : ℝ} {x y : X} (hx : x ∈ B) (hy : y ∈ B)
    {g h : G} (hd : dist (g • x) (h • y) ≤ r) : g⁻¹ * h ∈ overlap G B r := by
  refine ⟨y, ⟨y, hy, (dist_self y).trans_le (dist_nonneg.trans hd)⟩, x, hx, ?_⟩
  rwa [← dist_smul g, ← mul_smul, mul_inv_cancel_left, dist_comm]

/-- A bound on signed letters controls displacement by all elements. -/
theorem orbit_upper {ι : Type*} [Finite ι] (P : Generators G ι) (x : X) :
    ∃ L : ℝ, ∀ g : G, dist x (g • x) ≤ L * P.wordLength g := by
  obtain ⟨L, hL⟩ := (finite_range fun a ↦ dist x (P.wordProd [a] • x)).bddAbove
  refine ⟨L, fun g ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [show P.wordProd (a :: w) = P.wordProd [a] * P.wordProd w from
      P.wordProd_append [a] w, mul_smul, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm]
    refine (dist_triangle _ (P.wordProd [a] • x) _).trans (add_le_add ?_ ?_)
    · exact hL (mem_range_self a)
    · rwa [dist_smul]

namespace QuasiGeodesicSpace

variable (hq : QuasiGeodesicSpace X c b) (hb : 0 < b)
  (cover : ∀ y : X, ∃ (g : G) (x : X), x ∈ B ∧ g • x = y) {o : X} (ho : o ∈ B)

include cover ho in
private theorem along_steps {p : ℕ → G → Prop}
    (start : ∀ g, g ∈ overlap G B (2 * b) → p 1 g)
    (step : ∀ n g h, p n g → h ∈ overlap G B (2 * b) → p (n + 1) (g * h))
    {u : ℕ → X} (hu : u 0 = o) (hd : ∀ i, dist (u i) (u (i + 1)) ≤ 2 * b)
    (n : ℕ) (hn : 0 < n) (g : G) (x : X) (hx : x ∈ B) (he : g • x = u n) : p n g := by
  induction n generalizing g x with
  | zero => cases hn
  | succ n ih =>
    have hs := hd n
    rw [← he] at hs
    cases n with
    | zero =>
      rw [hu] at hs
      have h := mem_overlap_of_dist_le (g := (1 : G)) (h := g) ho hx (by simpa using hs)
      exact start _ (by simpa using h)
    | succ n =>
      obtain ⟨k, y, hy, hk⟩ := cover (u (n + 1))
      rw [← hk] at hs
      simpa using step _ _ _ (ih (Nat.succ_pos _) k y hy hk) (mem_overlap_of_dist_le hy hx hs)

include hq hb cover ho

/-- The precise set of overlaps generates, even before assuming finiteness. -/
def overlapGenerators : Generators G (overlap G B (2 * b)) where
  val := Subtype.val
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    let S := overlap G B (2 * b)
    let H := Subgroup.closure (range (Subtype.val : S → G))
    have mem (k) (hk : k ∈ S) : k ∈ H := Subgroup.subset_closure ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨n, u, hn, _, hu, he, hd⟩ := hq.steps hb o (g • o)
    exact along_steps cover ho (p := fun _ k ↦ k ∈ H) mem
      (fun _ _ _ hk hl ↦ H.mul_mem hk (mem _ hl)) hu hd n hn g o ho he.symm

theorem orbit_lower (g : G) :
    ((hq.overlapGenerators hb cover ho).wordLength g : ℝ) ≤
      (dist o (g • o) + b) * c / (b / c) + 1 := by
  let P := hq.overlapGenerators hb cover ho
  have mem (k) (hk : k ∈ overlap G B (2 * b)) : P.wordLength k ≤ 1 :=
    (P.wordLength_le_iff k).mpr ⟨[(⟨k, hk⟩, true)], le_rfl, by simp [P, overlapGenerators]⟩
  obtain ⟨n, u, hn, hlen, hu, he, hd⟩ := hq.steps hb o (g • o)
  have h := along_steps cover ho (p := fun m k ↦ P.wordLength k ≤ m) mem
    (fun _ _ _ hk hl ↦ (P.wordLength_mul_le _ _).trans (Nat.add_le_add hk (mem _ hl)))
    hu hd n hn g o ho he.symm
  exact (Nat.cast_le.mpr h).trans hlen

/-- Orbit comparison at a point of the covering set. -/
theorem orbit_quasiIsometry (hB : Bornology.IsBounded B)
    (hf : (overlap G B (2 * b)).Finite) :
    (hq.overlapGenerators hb cover ho).QuasiIsometryTo (fun g : G ↦ g • o) := by
  let P := hq.overlapGenerators hb cover ho
  let := P.normedGroup
  have := hf.to_subtype
  obtain ⟨L, hL⟩ := orbit_upper P o
  obtain ⟨R, hR⟩ := isBounded_iff.mp hB
  have hc := hq.1
  let A := max (max 1 L) (c / (b / c))
  let D := b * c / (b / c) + 1
  have hd : 0 ≤ D := by unfold D; positivity
  have hr : 0 ≤ R := dist_nonneg.trans (hR ho ho)
  refine ⟨⟨A, D, (le_max_left _ _).trans (le_max_left _ _), hd, fun g k ↦ ?_⟩,
    R, hr, fun y ↦ ?_⟩
  · change dist (g • o) (k • o) ≤ A * (P.wordLength (g⁻¹ * k) : ℝ) + D ∧
      (P.wordLength (g⁻¹ * k) : ℝ) ≤ A * dist (g • o) (k • o) + D
    rw [← dist_smul g⁻¹, inv_smul_smul, ← mul_smul]
    constructor
    · exact (hL _).trans ((mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (Nat.cast_nonneg _)).trans
          (le_add_of_nonneg_right hd))
    · refine (hq.orbit_lower hb cover ho _).trans ?_
      rw [add_mul, add_div, add_assoc, mul_div_assoc, mul_comm (dist _ _)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg) _
  · obtain ⟨g, x, hx, rfl⟩ := cover y
    exact ⟨g, (dist_smul _ _ _).trans_le (hR ho hx)⟩

omit ho in
/-- The exact overlap family generates and every orbit map is a quasi-isometry
for that family. The basepoint can be outside the covering set. -/
theorem svarc_milnor [Nonempty X] (hB : Bornology.IsBounded B)
    (hf : (overlap G B (2 * b)).Finite) :
    FG G ∧ ∃ P : Generators G (overlap G B (2 * b)), P.val = Subtype.val ∧
      ∀ x : X, P.QuasiIsometryTo (fun g : G ↦ g • x) := by
  obtain ⟨y⟩ := ‹Nonempty X›
  obtain ⟨_, o, ho, _⟩ := cover y
  let P := hq.overlapGenerators hb cover ho
  have := hf.to_subtype
  refine ⟨P.fg, P, rfl, fun x ↦ ?_⟩
  let := P.normedGroup
  have horb : QuasiIsometry (fun g : G ↦ g • o) :=
    hq.orbit_quasiIsometry hb cover ho hB hf
  exact horb.of_finiteDistance (g := fun g ↦ g • x)
    ⟨dist o x, dist_nonneg, fun g ↦ (dist_smul g o x).le⟩

end QuasiGeodesicSpace

end Metric
