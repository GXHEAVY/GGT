/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BallEnd
public import GGT.Metric.QuasiIsometry

/-!
# Quasi-isometries on components outside balls

**Source.** Krön, [§7, Theorem 6](https://arxiv.org/pdf/math/0010033#page=13),
obtains a homeomorphism of proper metric ends. We prove a set-level statement
on compatible components by moving the cuts, without choosing rays.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V W U : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {H : SimpleGraph U}
    {o : V} {p : W} {q : U} {f : V → W} {g : W → U}
    {a : D.BallEnd o} {b : E.BallEnd p} {d : H.BallEnd q}

def MapsBallEnd (f : V → W) (a : D.BallEnd o) (b : E.BallEnd p) : Prop :=
  ∀ m, ∃ n, MapsTo f (a.part n).supp (b.part m).supp

theorem MapsBallEnd.comp (hg : MapsBallEnd g b d) (hf : MapsBallEnd f a b) :
    MapsBallEnd (g ∘ f) a d := by
  intro m
  obtain ⟨n, hn⟩ := hg m
  obtain ⟨k, hk⟩ := hf n
  exact ⟨k, hn.comp hk⟩

theorem MapsBallEnd.unique {b' : E.BallEnd p} (h : MapsBallEnd f a b)
    (k : MapsBallEnd f a b') : b = b' := by
  apply BallEnd.ext
  funext n
  obtain ⟨i, hi⟩ := h n
  obtain ⟨j, hj⟩ := k n
  obtain ⟨x, hx, hy⟩ := a.common i j
  exact (hi hx).choose_spec.symm.trans (hj hy).choose_spec

namespace Connected

variable (c : D.Connected) (t : E.Connected)

include c in
theorem mapsBallEnd_of_bounded {u : V → V} {r : ℕ} (h : ∀ x, D.dist (u x) x ≤ r)
    (a : D.BallEnd o) : MapsBallEnd u a a := by
  intro m
  refine ⟨m + r, fun x hx ↦ c.mem_of_dist_le (a.nested (Nat.le_add_right _ _) hx)
    (h x) (fun z hz ↦ ?_)⟩
  have hd := c.dist_triangle (u := x) (v := z) (w := o)
  rw [dist_comm (u := x) (v := z)] at hd
  have := a.far _ hx
  change D.dist z o ≤ m at hz
  omega

include t in
theorem exists_mapsBallEnd {r : ℕ}
    (hadj : ∀ x y, D.Adj x y → E.dist (f y) (f x) ≤ r)
    (hfar : ∀ m : ℕ, ∃ n : ℕ, ∀ x, n < D.dist x o → m < E.dist (f x) p)
    (a : D.BallEnd o) : ∃ b : E.BallEnd p, MapsBallEnd f a b := by
  have hex (m : ℕ) : ∃ C : E.ComponentCompl {z | E.dist z p ≤ m},
      ∃ n, MapsTo f (a.part n).supp C.supp := by
    obtain ⟨n, hn⟩ := hfar (m + r)
    obtain ⟨x, hx⟩ := (a.part n).nonempty
    let K := {z | E.dist z p ≤ m}
    have out : f x ∉ K := not_le.mpr ((Nat.le_add_right _ _).trans_lt (hn x (a.far n hx)))
    let C := E.componentComplMk out
    refine ⟨C, n, fun y hy ↦ ?_⟩
    have step (u v : V) (hu : ¬ D.dist u o ≤ n) (ha : D.Adj u v) (h : f u ∈ C) :
        f v ∈ C := by
      refine t.mem_of_dist_le h (hadj u v ha) fun z hz ↦ ?_
      have hd := t.dist_triangle (u := f u) (v := z) (w := p)
      rw [dist_comm (u := f u) (v := z)] at hd
      have := hn u (lt_of_not_ge hu)
      change E.dist z p ≤ m at hz
      omega
    have he := ComponentCompl.eq_of_mem (fun v ↦ f v ∈ C)
      (fun u v hu hv ha ↦ propext ⟨step u v hu ha, step v u hv ha.symm⟩) hx hy
    exact he.mp (E.componentComplMk_mem out)
  choose C n hn using hex
  refine ⟨⟨C, ?_⟩, fun m ↦ ⟨n m, hn m⟩⟩
  intro i j hij
  have hs : {z | E.dist z p ≤ i} ⊆ {z | E.dist z p ≤ j} :=
    fun _ hz ↦ le_trans hz hij
  obtain ⟨x, hx, hy⟩ := a.common (n j) (n i)
  exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
    ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
      (Set.not_disjoint_iff.mpr ⟨f x, hn _ hx, hn _ hy⟩))

include c t

theorem exists_mapsBallEnd_of_embedding (p : W)
    (hf : let := c.vertexMetric; let := t.vertexMetric; Metric.QuasiIsometricEmbedding f)
    (a : D.BallEnd o) : ∃ b : E.BallEnd p, MapsBallEnd f a b := by
  let := c.vertexMetric
  let := t.vertexMetric
  obtain ⟨C, _, h⟩ := Metric.QuasiIsometricEmbedding.nat_bounds hf
  have bound (x y : V) : E.dist (f x) (f y) ≤ C * D.dist x y + C ∧
      D.dist x y ≤ C * E.dist (f x) (f y) + C := by
    have hx : (E.dist (f x) (f y) : ℝ) ≤ C * (D.dist x y : ℝ) + C ∧
        (D.dist x y : ℝ) ≤ C * (E.dist (f x) (f y) : ℝ) + C := h x y
    exact_mod_cast hx
  apply t.exists_mapsBallEnd (r := C + C) _ _ a
  · intro x y ha
    simpa [dist_eq_one_iff_adj.mpr ha.symm] using (bound y x).1
  · intro m
    refine ⟨C * (m + E.dist p (f o)) + C, fun x hx ↦ ?_⟩
    by_contra! he
    have hd := t.dist_triangle (u := f x) (v := p) (w := f o)
    exact hx.not_ge ((bound x o).2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left C (hd.trans (Nat.add_le_add_right he _))) _))

theorem exists_ballEnds_equiv (o : V) (p : W)
    (hf : let := c.vertexMetric; let := t.vertexMetric; Metric.QuasiIsometry f) :
    ∃ F : D.BallEnd o ≃ E.BallEnd p, ∀ a, MapsBallEnd f a (F a) := by
  let := c.vertexMetric
  let := t.vertexMetric
  obtain ⟨u, hu, R, h⟩ := Metric.QuasiIsometry.exists_quasiInverse hf
  obtain ⟨r, hr⟩ := exists_nat_gt R
  choose F hF using c.exists_mapsBallEnd_of_embedding (o := o) t p hf.1
  choose U hU using t.exists_mapsBallEnd_of_embedding (o := p) c o hu.1
  have h₁ (v : V) : D.dist (u (f v)) v ≤ r := by
    have he : (D.dist (u (f v)) v : ℝ) ≤ r := (h v p).1.trans hr.le
    exact_mod_cast he
  have h₂ (w : W) : E.dist (f (u w)) w ≤ r := by
    have he : (E.dist (f (u w)) w : ℝ) ≤ r := (h o w).2.trans hr.le
    exact_mod_cast he
  exact ⟨⟨F, U,
    fun e ↦ ((hU (F e)).comp (hF e)).unique (c.mapsBallEnd_of_bounded h₁ e),
    fun a ↦ ((hF (U a)).comp (hU a)).unique (t.mapsBallEnd_of_bounded h₂ a)⟩, hF⟩

end Connected
end SimpleGraph
