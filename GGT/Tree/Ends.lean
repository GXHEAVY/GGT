/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Ray
public import GGT.Tree.Expansion

/-!
# Ends of branching trees

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4(3)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
The exercise asks for infinitely many ends of a regular tree. We distinguish
binary sequences by finite cuts and only require two forward choices at each vertex.
-/

public section

namespace SimpleGraph.IsTree

open Filter Opposite

variable {V : Type*} {D : SimpleGraph V} (t : D.IsTree) {o : V}
include t

private theorem interval_adj {x y a : V} (h : D.Adj x y)
    (ha : a ∈ D.vertexInterval x y) : a = x ∨ a = y := by
  rw [t.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr h] at ha
  by_cases e : D.dist x a = 0
  · exact Or.inl (t.connected.dist_eq_zero_iff.mp e).symm
  · exact Or.inr (t.connected.dist_eq_zero_iff.mp (by omega))

/-- Cutting at `a` separates descendants of `a` from the other vertices. -/
theorem interval_iff_of_mem_component {a x y : V} {C : D.ComponentCompl {a}}
    (hx : x ∈ C) (hy : y ∈ C) :
    a ∈ D.vertexInterval o x ↔ a ∈ D.vertexInterval o y := by
  have step (u v : V) (hu : u ∉ ({a} : Set V)) (hv : v ∉ ({a} : Set V))
      (h : D.Adj u v) (ha : a ∈ D.vertexInterval o u) : a ∈ D.vertexInterval o v := by
    rcases t.vertexInterval_subset o v u ha with e | e
    · exact e
    rcases t.interval_adj h.symm e with rfl | rfl
    · exact (hv rfl).elim
    · exact (hu rfl).elim
  exact Iff.of_eq (ComponentCompl.eq_of_mem (fun v ↦ a ∈ D.vertexInterval o v)
    (fun u v hu hv h ↦ propext ⟨step u v hu hv h, step v u hv hu h.symm⟩) hx hy)

private theorem interval_ray {r : ℕ → V}
    (hr : ∀ n, D.Adj (r n) (r (n + 1))) (dr : ∀ n, D.dist o (r n) = n)
    {n m : ℕ} (hm : n ≤ m) {a : V} (ha : D.dist o a = n) :
    a ∈ D.vertexInterval o (r m) ↔ a = r n := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [t.connected.mem_vertexInterval, ha, dr, Nat.add_eq_left, t.connected.dist_eq_zero_iff]
  | succ m hm ih =>
    constructor
    · intro h
      rcases t.vertexInterval_subset o (r m) _ h with hx | hx
      · exact ih.mp hx
      rcases t.interval_adj (hr m) hx with rfl | rfl
      · rw [dr] at ha
        rw [ha]
      · rw [dr] at ha
        omega
    · intro he
      refine t.connected.mem_vertexInterval_of_mem_left ?_ (ih.mpr he)
      rw [t.connected.mem_vertexInterval, dr, dr, dist_eq_one_iff_adj.mpr (hr m)]

/-- A common end determines every vertex of a geodesic ray from a fixed root. -/
theorem ray_eq_of_end {r s : ℕ → V} {e : D.end}
    (hr : ∀ n, D.Adj (r n) (r (n + 1))) (dr : ∀ n, D.dist o (r n) = n)
    (hs : ∀ n, D.Adj (s n) (s (n + 1))) (ds : ∀ n, D.dist o (s n) = n)
    (er : ∀ K : Finset V, ∀ᶠ n in atTop, r n ∈ (e.val (op K)).supp)
    (es : ∀ K : Finset V, ∀ᶠ n in atTop, s n ∈ (e.val (op K)).supp) : r = s := by
  classical
  funext n
  let K : Finset V := {r n}
  obtain ⟨m, ⟨hm, hm'⟩, hmn⟩ := (((er K).and (es K)).and (eventually_ge_atTop n)).exists
  have cut : ∃ C : D.ComponentCompl {r n}, r m ∈ C ∧ s m ∈ C := by
    have : ∃ C : D.ComponentCompl (K : Set V), r m ∈ C ∧ s m ∈ C :=
      ⟨e.val (op K), hm, hm'⟩
    have hk : (K : Set V) = {r n} := by ext; simp [K]
    rwa [hk] at this
  obtain ⟨C, h, h'⟩ := cut
  exact (t.interval_ray hs ds hmn (dr n)).mp
    ((t.interval_iff_of_mem_component h h').mp ((t.interval_ray hr dr hmn (dr n)).mpr rfl))

/-- Repeating each bit twice allows a forced step, provided two consecutive
vertices cannot both have just one forward choice. -/
theorem exists_injective_ends_of_branching (o : V)
    (h : ∀ x, 0 < (D.outwardNeighbors o x).ncard)
    (hb : ∀ x y, D.Adj x y →
      1 < (D.outwardNeighbors o x).ncard ∨ 1 < (D.outwardNeighbors o y).ncard) :
    ∃ f : (ℕ → Bool) → D.end, Function.Injective f := by
  have hex (x : V) : ∃ f : Bool → V,
      (1 < (D.outwardNeighbors o x).ncard → Function.Injective f) ∧
      ∀ b, f b ∈ D.outwardNeighbors o x := by
    have fin := Set.finite_of_ncard_pos (h x)
    by_cases he : 1 < (D.outwardNeighbors o x).ncard
    · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff fin).mp he
      refine ⟨fun c ↦ if c then a else b, fun _ ↦ ?_, ?_⟩
      · rintro (_ | _) (_ | _) <;> simp [hab, Ne.symm hab]
      · rintro (_ | _) <;> simp [ha, hb]
    · obtain ⟨a, ha⟩ := (Set.ncard_pos fin).mp (h x)
      exact ⟨fun _ ↦ a, fun e ↦ (he e).elim, fun _ ↦ ha⟩
  choose f hf using hex
  let r (u : ℕ → Bool) : ℕ → V := Nat.rec o (fun n x ↦ f x (u (n / 2)))
  have adj (u : ℕ → Bool) (n : ℕ) : D.Adj (r u n) (r u (n + 1)) :=
    ((hf (r u n)).2 (u (n / 2))).1
  have depth (u : ℕ → Bool) (n : ℕ) : D.dist o (r u n) = n := by
    induction n with
    | zero => exact dist_self
    | succ n ih =>
      have hlt : D.dist o (r u n) < D.dist o (r u (n + 1)) := ((hf _).2 (u (n / 2))).2
      have := t.dist_eq_dist_add_one_of_adj o (adj u n)
      omega
  have hi (u : ℕ → Bool) : Function.Injective (r u) := by
    intro n m e
    exact (depth u n).symm.trans ((congrArg (D.dist o) e).trans (depth u m))
  choose e he using fun u ↦ exists_end_of_ray (r u) (hi u) (adj u)
  refine ⟨e, fun u v huv ↦ ?_⟩
  have eq := t.ray_eq_of_end (adj u) (depth u) (adj v) (depth v) (he u) (huv.symm ▸ he v)
  have bit (k : ℕ) (hk : 1 < (D.outwardNeighbors o (r u k)).ncard) :
      u (k / 2) = v (k / 2) := by
    apply (hf (r u k)).1 hk
    have hh : f (r u k) (u (k / 2)) = f (r v k) (v (k / 2)) := congrFun eq (k + 1)
    rwa [← eq] at hh
  funext n
  rcases hb _ _ (adj u (2 * n)) with hn | hn
  · simpa using bit (2 * n) hn
  · simpa only [show (2 * n + 1) / 2 = n by omega] using bit (2 * n + 1) hn

/-- Two forward choices at every step give an injection of infinite binary sequences. -/
theorem exists_injective_ends (o : V) (h : ∀ x, 1 < (D.outwardNeighbors o x).ncard) :
    ∃ f : (ℕ → Bool) → D.end, Function.Injective f :=
  t.exists_injective_ends_of_branching o (fun x ↦ Nat.zero_lt_of_lt (h x))
    fun x _ _ ↦ Or.inl (h x)

/-- Degree two is allowed, provided no two degree-two vertices are adjacent. -/
theorem uncountable_ends_of_branching (h : ∀ x, 2 ≤ (D.neighborSet x).ncard)
    (hb : ∀ x y, D.Adj x y → 3 ≤ (D.neighborSet x).ncard ∨ 3 ≤ (D.neighborSet y).ncard) :
    Uncountable D.end := by
  obtain ⟨o⟩ := t.connected.nonempty
  have bound (x : V) := t.ncard_le_outwardNeighbors_add_one o x
    (Set.finite_of_ncard_pos (Nat.zero_lt_of_lt (h x)))
  obtain ⟨_, hi⟩ := t.exists_injective_ends_of_branching o
    (fun x ↦ by have := h x; have := bound x; omega)
    (fun x y ha ↦ by have := hb x y ha; have := bound x; have := bound y; omega)
  have : Uncountable (ℕ → Bool) := uncountable_iff_forall_not_surjective.mpr fun f hf ↦ by
    obtain ⟨n, e⟩ := hf (fun i ↦ !f i i)
    have := congrFun e n
    simp at this
  exact hi.uncountable

/-- A locally finite tree of minimum degree three has uncountably many ends. -/
theorem uncountable_ends (h : ∀ x, 3 ≤ (D.neighborSet x).ncard) : Uncountable D.end :=
  t.uncountable_ends_of_branching (fun x ↦ Nat.le_trans (by decide : 2 ≤ 3) (h x))
    fun x _ _ ↦ Or.inl (h x)

end SimpleGraph.IsTree
