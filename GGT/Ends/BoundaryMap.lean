/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductMap
public import GGT.Ends.BallMap

/-!
# The boundary map of a quasi-isometric embedding of graphs

**Source.** Gouëzel, [§16, pp. 105–109](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105),
proves functoriality and a boundary homeomorphism in geodesic
hyperbolic spaces. We prove set-level
results on graph vertices and compatibility with the map to ball directions.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} {C : ℕ}
    {o : V} {p : W} {r s : ℕ → V} {f : V → W}

theorem SharesProducts.of_close (c : D.Connected) (h : D.IsGromovSequence o r)
    {K : ℕ} (hd : ∀ i, D.dist (s i) (r i) ≤ K) : D.SharesProducts o s r := by
  intro k
  obtain ⟨N, hN⟩ := h (k + K)
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have h₀ := hd i
  have h₁ := hN i hi j hj
  have h₂ := c.dist_triangle (u := s i) (v := r i) (w := r j)
  have h₃ := c.dist_triangle (u := o) (v := s i) (w := r i)
  omega

namespace GromovBoundary

variable (c : D.Connected) (d : E.Connected) (h : E.HasThinTriangles C)
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f)

/-- Apply the map term by term and pass to the generated equivalence. -/
def map (p : W) (x : D.GromovBoundary o) : E.GromovBoundary p :=
  Quot.lift (fun r : D.GromovSeq o ↦ mk (D := E) (o := p)
    ⟨f ∘ r.val, (c.sharesProducts_iff_of_embedding d h hf).mp r.property⟩)
    (fun _ _ hr ↦ sound ((c.sharesProducts_iff_of_embedding d h hf).mp hr)) x

include c d h hf

theorem map_mk (x : D.GromovSeq o) :
    map c d h hf p (mk x) = mk (D := E) (o := p)
      ⟨f ∘ x.val, (c.sharesProducts_iff_of_embedding d h hf).mp x.property⟩ := rfl

theorem map_injective (p : W) :
    Function.Injective (map (o := o) c d h hf p) := by
  intro x y
  induction x using Quot.inductionOn with
  | h u =>
    induction y using Quot.inductionOn with
    | h v =>
      change map c d h hf p (mk u) = map c d h hf p (mk v) → mk u = mk v
      rw [map_mk, map_mk, exact_iff d h]
      exact fun he ↦ sound ((c.sharesProducts_iff_of_embedding d h hf).mpr he)

theorem map_eq_of_close {g : V → W}
    (hg : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding g)
    {K : ℕ} (hK : ∀ v, E.dist (f v) (g v) ≤ K) (p : W) (x : D.GromovBoundary o) :
    map c d h hf p x = map c d h hg p x := by
  induction x using Quot.inductionOn with
  | h u =>
    change map c d h hf p (mk u) = map c d h hg p (mk u)
    rw [map_mk, map_mk]
    exact sound (SharesProducts.of_close d ((c.sharesProducts_iff_of_embedding d h hg).mp
      u.property) (K := K) (fun i ↦ hK (u.val i)))

theorem map_comp {U : Type*} {F : SimpleGraph U} (e : F.Connected)
    {B : ℕ} (ht : F.HasThinTriangles B) {g : W → U}
    (hg : let := d.vertexMetric; let := e.vertexMetric; Metric.QuasiIsometricEmbedding g)
    (p : W) (q : U) (x : D.GromovBoundary o) :
    map d e ht hg q (map c d h hf p x) =
      map c e ht (f := g ∘ f) (by
        let := c.vertexMetric
        let := d.vertexMetric
        let := e.vertexMetric
        exact Metric.QuasiIsometricEmbedding.comp hg hf) q x := by
  induction x using Quot.inductionOn with
  | h u => rfl

theorem mapsBallEnd (p : W) (x : D.GromovBoundary o) :
    MapsBallEnd f (x.toBallEnd c) ((map c d h hf p x).toBallEnd d) := by
  induction x using Quot.inductionOn with
  | h u =>
    obtain ⟨b, hb⟩ := c.exists_mapsBallEnd_of_embedding d p hf ((mk u).toBallEnd c)
    let v : E.GromovSeq p := ⟨f ∘ u.val, (c.sharesProducts_iff_of_embedding d h hf).mp u.property⟩
    have eq : (mk v).toBallEnd d = b := by
      apply (v.property.exists_ballEnd d).unique (reaches d v)
      intro m
      obtain ⟨n, hn⟩ := hb m
      exact (reaches c u n).mono fun _ hx ↦ hn hx
    change MapsBallEnd f ((mk u).toBallEnd c) ((mk v).toBallEnd d)
    rwa [eq]

theorem naturality {F : D.BallEnd o → E.BallEnd p} (hF : ∀ a, MapsBallEnd f a (F a))
    (x : D.GromovBoundary o) :
    (map c d h hf p x).toBallEnd d = F (x.toBallEnd c) :=
  (mapsBallEnd c d h hf p x).unique (hF _)

omit hf in
theorem map_bijective (p : W)
    (hq : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometry f) :
    Function.Bijective (map (o := o) c d h hq.1 p) := by
  let := c.vertexMetric
  let := d.vertexMetric
  obtain ⟨g, hg, R, hR⟩ := Metric.QuasiIsometry.exists_quasiInverse hq
  obtain ⟨K, hK⟩ := exists_nat_gt R
  obtain ⟨B, hb⟩ := c.thin_of_embedding d h hq.1
  refine ⟨map_injective c d h hq.1 p, fun y ↦ ⟨map d c hb hg.1 o y, ?_⟩⟩
  induction y using Quot.inductionOn with
  | h v =>
    change map c d h hq.1 p (map d c hb hg.1 o (mk v)) = mk v
    rw [map_mk, map_mk]
    apply sound
    apply SharesProducts.of_close d v.property (K := K)
    intro i
    have hu : (E.dist (f (g (v.val i))) (v.val i) : ℝ) ≤ K := (hR o (v.val i)).2.trans hK.le
    exact Nat.cast_le.mp hu

end GromovBoundary
end SimpleGraph
