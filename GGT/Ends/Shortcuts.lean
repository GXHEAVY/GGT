/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.QuasiVisible
public import GGT.Metric.DoubleRay

/-!
# Adding selected edges to obtain a geodesic ray

**Source.** Seward, [Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
uses all edges of bounded length for Hamiltonian paths. For geodesics
we select only the edges between successive samples of a quasi-isometric ray.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V : Type*} {D E : SimpleGraph V} {o : V} {a : D.BallEnd o}
    {b : E.BallEnd o} {R : ℕ}

theorem BallEnd.QuasiVisible.sample (h : a.QuasiVisible) (c : D.Connected) :
    ∃ (s : ℕ → V) (R : ℕ), s 0 = o ∧ (∀ i, D.dist (s i) (s (i + 1)) ≤ R) ∧
      (∀ i j, j ≤ i + D.dist (s i) (s j)) ∧
      ∀ m, ∀ᶠ n in atTop, s n ∈ (a.part m).supp := by
  obtain ⟨r, C, hC, hr, he⟩ := h
  let L := D.dist o (r 0)
  let T := C + (C * L + C)
  have hT : 0 < T := by unfold T; omega
  let s (i : ℕ) := if i = 0 then o else r (T * i)
  have close (i : ℕ) : D.dist (s i) (r (T * i)) ≤ L := by
    by_cases hi : i = 0
    · simp [s, hi, L]
    simp [s, hi]
  refine ⟨s, L + (C * T + C), by simp [s], ?_, ?_, ?_⟩
  · intro i
    have hu := (hr (T * i) (T * (i + 1)) (Nat.mul_le_mul_left T (Nat.le_succ i))).1
    rw [Nat.mul_succ, Nat.add_sub_cancel_left] at hu
    have hs : s (i + 1) = r (T * i + T) := by simp [s, Nat.mul_succ]
    rw [hs]
    exact c.dist_triangle.trans (Nat.add_le_add (close i) hu)
  · intro i j
    by_cases hij : i < j
    · have hl := (hr (T * i) (T * j) (Nat.mul_le_mul_left T hij.le)).2
      rw [← Nat.mul_sub, show r (T * j) = s j by simp [s, show j ≠ 0 by omega]] at hl
      have ht := c.dist_triangle (u := r (T * i)) (v := s i) (w := r (T * j))
      rw [dist_comm (u := r (T * i)) (v := s i),
        show r (T * j) = s j by simp [s, show j ≠ 0 by omega]] at ht
      have hd := Nat.mul_le_mul_left C
        (ht.trans (Nat.add_le_add_right (close i) (D.dist (s i) (s j))))
      rw [Nat.mul_add] at hd
      have hu : C * (j - i) ≤ C * D.dist (s i) (s j) := by
        have hx := Nat.le_mul_of_pos_right (C * L + C) (by omega : 0 < j - i)
        have ht' : T * (j - i) = C * (j - i) + (C * L + C) * (j - i) :=
          Nat.add_mul _ _ _
        rw [ht'] at hl
        omega
      have := Nat.le_of_mul_le_mul_left hu hC
      omega
    omega
  · intro m
    obtain ⟨k, hk⟩ := eventually_atTop.1 (he m)
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [show s n = r (T * n) by simp [s, show n ≠ 0 by omega]]
    exact hk _ (hn.le.trans (Nat.le_mul_of_pos_left n hT))

/-- Add the consecutive pairs of a sequence, ignoring loops. -/
def withSteps (D : SimpleGraph V) (s : ℕ → V) : SimpleGraph V where
  Adj x y := D.Adj x y ∨ x ≠ y ∧ ∃ i, (x = s i ∧ y = s (i + 1)) ∨ (y = s i ∧ x = s (i + 1))
  symm := ⟨fun _ _ h ↦ h.imp Adj.symm fun ⟨hne, i, hi⟩ ↦ ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun e ↦ e.ne rfl) (fun e ↦ e.1 rfl)⟩

theorem le_withSteps (D : SimpleGraph V) (s : ℕ → V) : D ≤ D.withSteps s :=
  fun _ _ h ↦ .inl h

theorem Connected.withSteps_dist (c : D.Connected) {s : ℕ → V}
    (hl : ∀ i j, j ≤ i + D.dist (s i) (s j)) (n : ℕ) :
    (D.withSteps s).dist (s 0) (s n) = n := by
  have t := c.mono (D.le_withSteps s)
  have lower (k : ℕ) (x : V) (hx : (D.withSteps s).dist x (s 0) ≤ k) :
      ∀ j, j ≤ k + D.dist x (s j) := by
    induction k generalizing x with
    | zero =>
      rw [t.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)]
      exact hl 0
    | succ k ih =>
      intro j
      rcases (t.dist_le_succ_iff _ _ _).mp hx with h | ⟨u, hu, ha⟩
      · have := ih x h j
        omega
      rcases ha with e | ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hd := c.dist_triangle (u := u) (v := x) (w := s j)
        rw [dist_eq_one_iff_adj.mpr e] at hd
        have := ih u hu j
        omega
      · have hi := ih _ hu i
        rw [dist_self] at hi
        have := hl (i + 1) j
        omega
      · have hi := ih _ hu (i + 1)
        rw [dist_self] at hi
        have := hl i j
        omega
  have upper (k : ℕ) : (D.withSteps s).dist (s 0) (s k) ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ne : s k ≠ s (k + 1) := by
        intro h
        have h' := hl k (k + 1)
        rw [h, dist_self] at h'
        omega
      have ha : (D.withSteps s).Adj (s k) (s (k + 1)) := .inr ⟨ne, k, .inl ⟨rfl, rfl⟩⟩
      exact t.dist_triangle.trans (Nat.add_le_add ih (dist_eq_one_iff_adj.mpr ha).le)
  have he := lower _ (s n) le_rfl n
  rw [dist_self, dist_comm] at he
  exact le_antisymm (upper n) (by simpa using he)

theorem Connected.mapsBallEnd_between (c : D.Connected) (lo : D ≤ E)
    (hi : E ≤ D.stepGraph R) (hr : 0 < R) (a : D.BallEnd o) :
    ∃ b : E.BallEnd o, MapsBallEnd id a b := by
  have t := c.mono lo
  refine t.exists_mapsBallEnd (r := 1) (fun _ _ h ↦ (dist_eq_one_iff_adj.mpr (lo h).symm).le)
    (fun m ↦ ⟨R * m, fun x hx ↦ ?_⟩) a
  by_contra! hn
  exact hx.not_ge ((c.stepGraph_bounds hr x o).2.trans
    (Nat.mul_le_mul_left _ (((t x o).dist_anti hi).trans hn)))

theorem MapsBallEnd.reverse_between (h : MapsBallEnd id a b) (c : D.Connected) (lo : D ≤ E)
    (hi : E ≤ D.stepGraph R) : MapsBallEnd id b a := by
  have t := c.mono lo
  have adj (x y : V) (e : E.Adj x y) : D.dist (id y) (id x) ≤ R := (hi e.symm).2.2
  obtain ⟨d, hd⟩ := c.exists_mapsBallEnd adj
    (fun m ↦ ⟨m, fun x hx ↦ lt_of_lt_of_le hx ((c x o).dist_anti lo)⟩) b
  have eq := (hd.comp h).unique (c.mapsBallEnd_of_bounded (u := id) (r := 0) (by simp) a)
  exact eq ▸ hd

theorem BallEnd.quasiVisible_iff_shortcuts (c : D.Connected) :
    a.QuasiVisible ↔ ∃ (R : ℕ) (E : SimpleGraph V) (b : E.BallEnd o),
      0 < R ∧ D ≤ E ∧ E ≤ D.stepGraph R ∧ MapsBallEnd id a b ∧ b.Visible := by
  constructor
  · intro h
    obtain ⟨s, R, h₀, hu, hl, he⟩ := h.sample c
    have hi : D.withSteps s ≤ D.stepGraph (R + 1) := by
      intro x y e
      rcases e with ha | ⟨hne, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact D.le_stepGraph (Nat.succ_pos R) ha
      · exact ⟨hne, c _ _, Nat.le_succ_of_le (hu i)⟩
      · exact ⟨hne, c _ _, dist_comm.trans_le (Nat.le_succ_of_le (hu i))⟩
    obtain ⟨d, hd⟩ := c.mapsBallEnd_between (D.le_withSteps s) hi (Nat.succ_pos _) a
    refine ⟨_, _, d, Nat.succ_pos _, D.le_withSteps s, hi, hd, s, h₀, ?_, ?_, ?_⟩
    · intro i
      refine .inr ⟨?_, i, .inl ⟨rfl, rfl⟩⟩
      intro h
      have hx := hl i (i + 1)
      rw [h, dist_self] at hx
      omega
    · intro n
      rw [← h₀]
      exact c.withSteps_dist hl n
    · intro m
      obtain ⟨k, hk⟩ := hd m
      exact (he k).mono fun _ hx ↦ hk hx
  · rintro ⟨R, E, b, hR, lo, hi, hm, hv⟩
    have t := c.mono lo
    obtain ⟨r, C, hC, hd, he⟩ := hv.quasiVisible t
    refine ⟨r, R * C, Nat.mul_pos hR hC, fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨hu, hl⟩ := hd i j hij
      constructor
      · rw [Nat.mul_assoc, ← Nat.mul_add]
        exact (c.stepGraph_bounds hR _ _).2.trans (Nat.mul_le_mul_left _
          (((t _ _).dist_anti hi).trans hu))
      · have hle := Nat.le_mul_of_pos_left C hR
        exact hl.trans (Nat.add_le_add (Nat.mul_le_mul hle ((c _ _).dist_anti lo)) hle)
    · obtain ⟨m, h⟩ := hm.reverse_between c lo hi k
      exact (he m).mono fun _ hx ↦ h hx

end SimpleGraph
