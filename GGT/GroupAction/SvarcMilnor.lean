/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.GraphOrbit
public import GGT.Growth.QuasiIsometry

/-!
# Švarc–Milnor for actions on graphs

**Source.** Clara Löh, *Geometric Group Theory*,
[Prop. 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111).
We follow a shortest walk on vertices. If every vertex is within `R` of the orbit,
successive choices near the walk differ by a move of length at most `2 * R + 1`.
Only the stabiliser of the chosen vertex needs to be finite.
-/

@[expose] public section

open Set MulAction

namespace SimpleGraph.InvariantUnder

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V}
  (ha : D.InvariantUnder G) (c : D.Connected) (o : V)
  {R : ℕ} (hd : ∀ x : V, ∃ g : G, D.dist (g • o) x ≤ R)

include ha c

/-- An upper bound on displacements of generators controls the whole orbit map. -/
theorem dist_smul_le_wordLength {ι : Type*} (P : Group.Generators G ι) {L : ℕ}
    (hL : ∀ i, D.dist (P.val i • o) o ≤ L) (g : G) :
    D.dist (g • o) o ≤ L * P.wordLength g := by
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [show P.wordProd (a :: w) = P.wordProd [a] * P.wordProd w from
      P.wordProd_append [a] w, mul_smul, List.length_cons, Nat.mul_succ]
    refine (c.dist_triangle (v := P.wordProd [a] • o)).trans (Nat.add_le_add ?_ ?_)
    · rwa [ha.dist_smul]
    · obtain ⟨i, b⟩ := a
      cases b
      · simp only [Group.Generators.wordProd_singleton, Bool.cond_false]
        rw [← ha.dist_smul (P.val i), smul_inv_smul, dist_comm]
        exact hL i
      · simpa using hL i

include hd

/-- Follow a walk of length at most `r` through orbit points. At radius zero
one move may still be needed for a nontrivial stabiliser element. -/
private theorem along_walk {p : ℕ → G → Prop}
    (start : ∀ g : G, D.dist (g • o) o ≤ 2 * R + 1 → p 1 g)
    (step : ∀ n g h, p n g → D.dist (h • o) o ≤ 2 * R + 1 → p (n + 1) (g * h))
    (r : ℕ) (y : V) (g : G) (hy : D.dist y o ≤ r) (hg : D.dist (g • o) y ≤ R) :
    p (r + 1) g := by
  induction r generalizing y g with
  | zero =>
    obtain rfl := c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hy)
    exact start _ (by omega)
  | succ r ih =>
    obtain ⟨z, hz, hzy⟩ : ∃ z, D.dist z o ≤ r ∧ D.dist z y ≤ 1 := by
      rcases (c.dist_le_succ_iff y o r).mp hy with h | ⟨z, hz, ha⟩
      · exact ⟨y, h, by simp⟩
      · exact ⟨z, hz, (dist_eq_one_iff_adj.mpr ha).le⟩
    obtain ⟨k, hk⟩ := hd z
    have hs : D.dist ((k⁻¹ * g) • o) o ≤ 2 * R + 1 := by
      rw [ha.dist_orbit, dist_comm]
      have h₁ := c.dist_triangle (u := k • o) (v := z) (w := g • o)
      have h₂ := c.dist_triangle (u := z) (v := y) (w := g • o)
      rw [dist_comm] at hg
      omega
    simpa using step _ _ _ (ih z k hz hk) hs

/-- Elements moving the base vertex by at most `2R+1` generate the group. -/
def orbitGenerators : Group.Generators G {g : G | D.dist (g • o) o ≤ 2 * R + 1} where
  val := Subtype.val
  closure_eq_top := by
    rw [Subgroup.eq_top_iff']
    intro g
    let S := {g : G | D.dist (g • o) o ≤ 2 * R + 1}
    let H := Subgroup.closure (range (Subtype.val : S → G))
    have hs (h : G) (hh : D.dist (h • o) o ≤ 2 * R + 1) : h ∈ H :=
      Subgroup.subset_closure ⟨⟨h, hh⟩, rfl⟩
    exact ha.along_walk c o hd (p := fun _ x ↦ x ∈ H) hs
      (fun _ _ _ hx hy ↦ H.mul_mem hx (hs _ hy)) _ (g • o) g le_rfl (by simp)

theorem orbit_wordLength_le (g : G) :
    (ha.orbitGenerators c o hd).wordLength g ≤ D.dist (g • o) o + 1 := by
  let P := ha.orbitGenerators c o hd
  have start (k : G) (hk : D.dist (k • o) o ≤ 2 * R + 1) : P.wordLength k ≤ 1 := by
    exact (P.wordLength_le_iff k).mpr ⟨[(⟨k, hk⟩, true)], le_rfl, by simp [P, orbitGenerators]⟩
  refine ha.along_walk c o hd (p := fun n x ↦ P.wordLength x ≤ n) start ?_
    _ (g • o) g le_rfl (by simp)
  exact fun _ _ _ hx hy ↦ (P.wordLength_mul_le _ _).trans (Nat.add_le_add hx (start _ hy))

/-- The orbit map for the bounded-displacement family is a quasi-isometry. -/
theorem orbit_quasiIsometry :
    let := (ha.orbitGenerators c o hd).normedGroup
    let := c.vertexMetric
    Metric.QuasiIsometry (fun g : G ↦ g • o) := by
  let P := ha.orbitGenerators c o hd
  let := P.normedGroup
  let := c.vertexMetric
  let L := 2 * R + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  refine ⟨⟨L, 1, by exact_mod_cast hL, zero_le_one, fun g h ↦ ?_⟩,
    R, by positivity, fun y ↦ ?_⟩
  · have hu := ha.dist_smul_le_wordLength c o P (L := L) (fun i ↦ i.property) (g⁻¹ * h)
    have hl := ha.orbit_wordLength_le c o hd (g⁻¹ * h)
    rw [ha.dist_orbit, dist_comm] at hu hl
    have hle := hl.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hL) 1)
    change (D.dist (g • o) (h • o) : ℝ) ≤ L * (P.wordLength (g⁻¹ * h) : ℝ) + 1 ∧
      (P.wordLength (g⁻¹ * h) : ℝ) ≤ L * (D.dist (g • o) (h • o) : ℝ) + 1
    exact_mod_cast And.intro (Nat.le_succ_of_le hu) hle
  · obtain ⟨g, hg⟩ := hd y
    exact ⟨g, Nat.cast_le.mpr hg⟩

omit hd
include o

variable [D.LocallyFinite] [Finite (orbitRel.Quotient G V)] [Finite (stabilizer G o)]

/-- Graph Švarc–Milnor gives finite generation without assuming a generating family. -/
theorem fg : Group.FG G := by
  obtain ⟨r, h⟩ := ha.exists_radius o
  have := (c.finite_displacement (G := G) o (2 * r + 1)).to_subtype
  exact Group.fg_iff.mpr ⟨_, (ha.orbitGenerators c o h).closure_eq_top, finite_range _⟩

/-- The same orbit map works for any finite generating family. -/
theorem svarc_milnor {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    let := P.normedGroup
    let := c.vertexMetric
    Metric.QuasiIsometry (fun g : G ↦ g • o) := by
  obtain ⟨r, h⟩ := ha.exists_radius o
  have := (c.finite_displacement (G := G) o (2 * r + 1)).to_subtype
  let Q := ha.orbitGenerators c o h
  let := P.normedGroup
  let := Q.normedGroup
  let := c.vertexMetric
  exact @Metric.QuasiIsometry.comp G G V P.normedGroup.toPseudoMetricSpace
    Q.normedGroup.toPseudoMetricSpace _ id (fun g : G ↦ g • o)
    (ha.orbit_quasiIsometry c o h) (P.isQuasiIsometry_id Q)

end SimpleGraph.InvariantUnder
