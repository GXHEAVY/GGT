/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.MorseRay
public import GGT.Metric.Hyperbolicity

/-!
# Stability of infinite quasi-geodesics in modular graphs with finite intervals

**Source.** Gouëzel, [§11, pp. 73–74](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=73),
for the Morse lemma on finite segments. We use arbitrarily late finite
segments passing through each vertex of an extracted ray.
Compare [Abbott and Manning, Theorem 2.5](https://arxiv.org/pdf/2105.02333#page=5)
for quasi-geodesics with the same endpoints.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {C A L : ℕ} {r s : ℕ → V}

theorem IsQuasiGeodesic.of_close {n : ℕ} (hr : D.IsQuasiGeodesic A n r)
    (c : D.Connected) (h : ∀ i, D.dist (r i) (s i) ≤ L) :
    D.IsQuasiGeodesic (A + A * (L + L) + L + L) n s := by
  constructor
  · intro i hi
    have h₁ := c.dist_triangle (u := s i) (v := r i) (w := s (i + 1))
    rw [dist_comm (u := s i) (v := r i)] at h₁
    have h₂ := c.dist_triangle (u := r i) (v := r (i + 1)) (w := s (i + 1))
    have h₃ := hr.step i hi
    have h₄ := h i
    have h₅ := h (i + 1)
    omega
  intro i j hi hj
  have hu : D.dist (r i) (r j) ≤ D.dist (s i) (s j) + (L + L) := by
    have h₁ := c.dist_triangle (u := r i) (v := s i) (w := r j)
    have h₂ := c.dist_triangle (u := s i) (v := s j) (w := r j)
    rw [dist_comm (u := s j) (v := r j)] at h₂
    have h₃ := h i
    have h₄ := h j
    omega
  have hf := hr.time i j hi hj
  have ht := Nat.mul_le_mul_left A hu
  rw [Nat.mul_add] at ht
  rw [Nat.mul_succ] at hf ⊢
  have ht' := Nat.mul_le_mul_right (D.dist (s i) (s j))
    (show A ≤ A + A * (L + L) + L + L by omega)
  omega

/-- On a shortest walk through y, any vertex within B of x
has distance at most B from y if x and y have equal radius.
We use this to bound the distance from x to y. -/
theorem Connected.radial_bound (c : D.Connected) {x y v z : V} {B : ℕ}
    (p : D.Walk o y) (q : D.Walk y v) (hp : p.length = D.dist o y)
    (hq : q.length = D.dist y v) (hy : y ∈ D.vertexInterval o v)
    (he : D.dist o y = D.dist o x) (hz : z ∈ (p.append q).support)
    (hd : D.dist x z ≤ B) : D.dist x y ≤ 2 * B := by
  have ht := c.dist_triangle (u := x) (v := z) (w := y)
  have ha := c.dist_triangle (u := o) (v := x) (w := z)
  have hb := c.dist_triangle (u := o) (v := z) (w := x)
  rw [dist_comm (u := z) (v := x)] at hb
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with h | h
  · have := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp h)
    omega
  · have hu := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hq h)
    have hv := c.mem_vertexInterval.mp hy
    have hw := c.dist_triangle (u := o) (v := z) (w := v)
    rw [dist_comm (u := y) (v := z)] at hu
    omega

/-- The bound is uniform in the quasi-geodesic and the basepoint at bounded
initial displacement. In the reverse direction the parameter is the radius. -/
theorem Connected.infinite_morse (c : D.Connected) (h : D.HasThinTriangles C)
    (med : ∀ x y z, ∃ m, D.IsMedianVertex x y z m)
    (fin : ∀ x y, (D.vertexInterval x y).Finite) (A L : ℕ) :
    ∃ B : ℕ, ∀ (o : V) (r : ℕ → V), D.dist (r 0) o ≤ L →
      (∀ n, D.IsQuasiGeodesic A n r) →
      ∃ s : ℕ → V, s 0 = o ∧ (∀ n, D.Adj (s n) (s (n + 1))) ∧
        (∀ n, D.dist o (s n) = n) ∧ (∀ k, ∃ i, D.dist (s k) (r i) ≤ B) ∧
        ∀ i, D.dist (r i) (s (D.dist o (r i))) ≤ 2 * B := by
  obtain ⟨M, hM⟩ := c.morse h (A + A * (L + L) + L + L)
  refine ⟨M + L, fun o r h₀ hr ↦ ?_⟩
  let f (i : ℕ) := if i = 0 then o else r i
  have hfo : f 0 = o := by simp [f]
  have close (i : ℕ) : D.dist (r i) (f i) ≤ L := by
    by_cases hi : i = 0
    · simpa [hi, hfo] using h₀
    simp [f, hi]
  have hf (n : ℕ) := (hr n).of_close c close
  obtain ⟨s, hs, ha, hd, hu⟩ := (c.gromovSequence_of_prefixes h (f 0) hf).extract_ray c med fin
  rw [← hfo]
  refine ⟨s, hs, ha, hd, ?_, ?_⟩
  · intro k
    obtain ⟨j, _, hj⟩ := hu k 0
    obtain ⟨w, hw, hh⟩ := c.exists_shortest_through hj
    obtain ⟨i, _, hi⟩ := (hM (hf j) w hw).1 _ hh
    exact ⟨i, c.dist_triangle.trans (Nat.add_le_add hi (dist_comm.trans_le (close i)))⟩
  · intro i
    let k := D.dist (f 0) (r i)
    obtain ⟨j, hj, hy⟩ := hu k i
    obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist (f 0) (s k)
    obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist (s k) (f j)
    have hw : (p.append q).length = D.dist (f 0) (f j) := by
      rw [Walk.length_append, hp, hq, c.mem_vertexInterval.mp hy]
    obtain ⟨z, hz, he⟩ := (hM (hf j) _ hw).2 i hj
    exact c.radial_bound p q hp hq hy (hd k) hz
      (c.dist_triangle.trans ((Nat.add_le_add (close i) he).trans_eq (Nat.add_comm _ _)))

end SimpleGraph
