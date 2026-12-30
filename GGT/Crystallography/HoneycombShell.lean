/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.HoneycombDual

/-!
# Coordination sequence of the honeycomb

**Sources.** [Nakamura et al., Example 3.2](https://journals.iucr.org/a/issues/2021/02/00/pl5008/index.html)
give the shell formula. We count with
[Eppstein's two layers, §2](https://arxiv.org/pdf/0807.2218#page=2)
for the [Graf and Porta moves, equation (7)](https://arxiv.org/pdf/1207.5989#page=6).
The signed difference of two triples works from either type of site.
-/

@[expose] public section

open SimpleGraph IntegerGrid

namespace Honeycomb

/-- Move the starting site to zero and orient the other layer towards sum one. -/
def displacement (p q : Site) : Fin 3 → ℤ :=
  if p.1 then coords p - coords q else coords q - coords p

theorem displacement_injective (p : Site) : Function.Injective (displacement p) := by
  intro q r h
  apply coords_injective
  cases hp : p.1 <;> simpa [displacement, hp] using h

private theorem sum_coords (p : Site) :
    ∑ i, coords p i = if p.1 then 1 else 0 := by
  simp [Fin.sum_univ_three, coords]
  omega

theorem range_displacement (p : Site) : Set.range (displacement p) = layers (Fin 3) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    cases hp : p.1 <;> cases hq : q.1 <;>
      simp [layers, displacement, hp, hq, Finset.sum_sub_distrib, sum_coords]
  · intro hx
    simp only [layers, Set.mem_ofPred_eq] at hx
    cases hp : p.1
    · have h : x + coords p ∈ layers (Fin 3) := by
        simpa [layers, Finset.sum_add_distrib, sum_coords, hp] using hx
      obtain ⟨q, hq⟩ := onto_layers ⟨_, h⟩
      exact ⟨q, by simp [displacement, hp, hq]⟩
    · have h : coords p - x ∈ layers (Fin 3) := by
        simp [layers, Finset.sum_sub_distrib, sum_coords, hp]
        omega
      obtain ⟨q, hq⟩ := onto_layers ⟨_, h⟩
      exact ⟨q, by simp [displacement, hp, hq]⟩

theorem mem_shell_iff (p q : Site) (n : ℕ) :
    q ∈ net.shell p n ↔ ∑ i, (displacement p q i).natAbs = n := by
  rw [net.mem_shell, ← (axisSteps.connected p q).coe_dist_eq_edist, dist, Nat.cast_inj]
  cases hp : p.1
  · rw [← dist, dist_comm, dist]
    simp [displacement, hp, taxi]
  · simp [displacement, hp, taxi]

/-- Rotate the sector whose first coordinate is positive and second nonpositive.
The third coordinate runs from minus the negative mass to just below the positive mass. -/
def shellTriple (n : ℕ) (p : Fin 3 × Fin n) : Fin 3 → ℤ :=
  let t : ℤ := p.2.val
  let x := min (↑((n + 1) / 2 : ℕ) : ℤ) (n - t)
  let y := -min (↑(n / 2 : ℕ) : ℤ) t
  let z := t - ↑(n / 2 : ℕ)
  ![![x, y, z], ![z, x, y], ![y, z, x]] p.1

theorem shellTriple_injective (n : ℕ) : Function.Injective (shellTriple n) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have ht := t.isLt
  have hu := u.isLt
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  fin_cases i <;> fin_cases j <;>
    simp [shellTriple, Fin.ext_iff] at h₀ h₁ h₂ ⊢ <;> omega

private theorem shellTriple_spec (n : ℕ) (p : Fin 3 × Fin n) :
    shellTriple n p ∈ layers (Fin 3) ∧ ∑ i, (shellTriple n p i).natAbs = n := by
  obtain ⟨i, t⟩ := p
  have ht := t.isLt
  fin_cases i <;> simp [layers, Fin.sum_univ_three, shellTriple] <;> omega

private theorem sector {n : ℕ} {x y z : ℤ} (hx : 0 < x) (hy : y ≤ 0)
    (hs : x + y + z = 0 ∨ x + y + z = 1) (hn : x.natAbs + y.natAbs + z.natAbs = n) :
    ∃ t : Fin n, x = min (↑((n + 1) / 2 : ℕ) : ℤ) (n - (t.val : ℤ)) ∧
      y = -min (↑(n / 2 : ℕ) : ℤ) (t.val : ℤ) ∧ z = (t.val : ℤ) - ↑(n / 2 : ℕ) := by
  refine ⟨⟨(z + ↑(n / 2 : ℕ)).toNat, by omega⟩, ?_⟩
  dsimp
  omega

theorem range_shellTriple {n : ℕ} (hn : 0 < n) :
    Set.range (shellTriple n) =
      {x ∈ layers (Fin 3) | ∑ i, (x i).natAbs = n} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact shellTriple_spec n p
  · rintro ⟨hs, hd⟩
    simp only [layers, Set.mem_ofPred_eq, Fin.sum_univ_three] at hs hd
    by_cases h : 0 < x 0 ∧ x 1 ≤ 0
    · obtain ⟨t, ha, hb, hc⟩ := sector h.1 h.2 hs hd
      refine ⟨(0, t), ?_⟩
      funext i
      fin_cases i <;> simp [shellTriple, ha, hb, hc]
    by_cases k : 0 < x 1 ∧ x 2 ≤ 0
    · obtain ⟨t, ha, hb, hc⟩ := sector (z := x 0) (n := n) k.1 k.2 (by omega) (by omega)
      refine ⟨(1, t), ?_⟩
      funext i
      fin_cases i <;> simp [shellTriple, ha, hb, hc]
    obtain ⟨t, ha, hb, hc⟩ := sector (n := n) (x := x 2) (y := x 0) (z := x 1)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨(2, t), ?_⟩
    funext i
    fin_cases i <;> simp [shellTriple, ha, hb, hc]

theorem displacement_shell (p : Site) {n : ℕ} (hn : 0 < n) :
    displacement p '' (net.shell p n : Set Site) = Set.range (shellTriple n) := by
  rw [range_shellTriple hn]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨by rw [← range_displacement p]; exact Set.mem_range_self q,
      (mem_shell_iff p q n).mp hq⟩
  · rintro ⟨hx, hd⟩
    rw [← range_displacement p] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨q, (mem_shell_iff p q n).mpr hd, rfl⟩

/-- The nth shell about any site has 3n points for positive n. -/
theorem shell_card (p : Site) {n : ℕ} (hn : 0 < n) : (net.shell p n).card = 3 * n := by
  have h := congrArg Set.ncard (displacement_shell p hn)
  rw [Set.ncard_image_of_injective _ (displacement_injective p), Set.ncard_coe_finset,
    Set.ncard_range_of_injective (shellTriple_injective n), Nat.card_prod, Nat.card_fin,
    Nat.card_fin] at h
  exact h

theorem shell_zero (p : Site) : net.shell p 0 = {p} := by
  ext q
  rw [net.mem_shell, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton, eq_comm]

end Honeycomb
