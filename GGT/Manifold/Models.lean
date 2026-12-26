/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Manifold.UniversalCover
public import GGT.Manifold.EuclideanLattice
public import GGT.Manifold.HyperbolicSpace

/-!
# Flat and hyperbolic universal covers

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.11 and Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119).
Use isometries to the models in the given dimension. The obstruction applies
to every compatible metric on the same topological base.
-/

@[expose] public section

open Metric Group Manifold Bundle

namespace Group.QuasiIsometricTo

variable {G H X Y : Type*} [Group G] [Group H] [MetricSpace X] [MetricSpace Y]

theorem transport (h : QuasiIsometricTo G X) (e : X ≃ᵢ Y) : QuasiIsometricTo G Y := by
  obtain ⟨n, P, f, hf⟩ := h
  let := P.normedGroup
  have he : QuasiIsometry e :=
    ⟨⟨1, 0, le_rfl, le_rfl, fun x y ↦ by simp [e.dist_eq]⟩,
      0, le_rfl, fun y ↦ ⟨e.symm y, by simp⟩⟩
  exact ⟨n, P, e ∘ f, he.comp hf⟩

theorem common (h : QuasiIsometricTo G X) (k : QuasiIsometricTo H X) :
    Group.QuasiIsometric G H := by
  obtain ⟨n, P, f, hf⟩ := h
  obtain ⟨m, Q, u, hu⟩ := k
  let := P.normedGroup
  let := Q.normedGroup
  obtain ⟨v, hv, _⟩ := QuasiIsometry.exists_quasiInverse (show QuasiIsometry u from hu)
  exact ⟨n, m, P, Q, v ∘ f, hv.comp hf⟩

end Group.QuasiIsometricTo

namespace Metric

universe u v

/-- The data upstairs for a Riemannian universal covering in dimension n.
Only a compatible metric on the base will be needed for the obstruction. -/
structure RiemannianCover (n : ℕ) (M : Type u) [MetricSpace M] where
  /-- The total space. -/
  space : Type v
  [metric : MetricSpace space]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) space]
  [bundle : RiemannianBundle (fun x : space ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [manifold : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 space]
  [continuousBundle : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : space ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
  [riemannian : IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) space]
  /-- The locally isometric universal covering projection. -/
  proj : space → M
  cover : IsUniversalCover proj

attribute [instance] RiemannianCover.metric RiemannianCover.charts RiemannianCover.bundle
  RiemannianCover.manifold RiemannianCover.continuousBundle RiemannianCover.riemannian

namespace RiemannianCover

variable {n : ℕ} {M : Type u} [MetricSpace M] (C : RiemannianCover.{u, v} n M)

/-- A flat metric has a Euclidean universal cover of the same dimension. -/
def IsFlat : Prop := Nonempty (C.space ≃ᵢ EuclideanSpace ℝ (Fin n))

/-- A hyperbolic metric has a real hyperbolic universal cover of the same dimension. -/
def IsHyperbolic : Prop := Nonempty (C.space ≃ᵢ HyperbolicSpace n)

variable [CompactSpace M]

theorem fundamental_model (b : M) : Group.QuasiIsometricTo (FundamentalGroup M b) C.space := by
  let F := EuclideanSpace ℝ (Fin n)
  let := ChartedSpace.locallyPathConnectedSpace F C.space
  let := ChartedSpace.locallyCompactSpace F C.space
  exact C.cover.quasiIsometricTo (IsRiemannianManifold.hasLengthMetric 𝓘(ℝ, F) C.space) b

theorem flat_comparison (h : C.IsFlat) (b : M) :
    Group.QuasiIsometricTo (FundamentalGroup M b) (EuclideanSpace ℝ (Fin n)) ∧
      Group.QuasiIsometric (FundamentalGroup M b) (IntLattice.Lattice n) := by
  obtain ⟨e⟩ := h
  have he := (C.fundamental_model b).transport e
  exact ⟨he, he.common (IntLattice.quasiIsometricTo_euclidean n)⟩

theorem hyperbolic_comparison (h : C.IsHyperbolic) (b : M) :
    Group.QuasiIsometricTo (FundamentalGroup M b) (HyperbolicSpace n) := by
  obtain ⟨e⟩ := h
  exact (C.fundamental_model b).transport e

end RiemannianCover

variable {M : Type u} [τ : TopologicalSpace M] {n : ℕ}

/-- Existence of a compatible base metric with a flat Riemannian universal cover. -/
def AdmitsFlat (M : Type u) [t : TopologicalSpace M] (n : ℕ) : Prop :=
  ∃ m : MetricSpace M, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
    ∃ C : RiemannianCover.{u, v} n M, C.IsFlat

/-- Existence of a compatible base metric with a hyperbolic Riemannian universal cover. -/
def AdmitsHyperbolic (M : Type u) [t : TopologicalSpace M] (n : ℕ) : Prop :=
  ∃ m : MetricSpace M, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
    ∃ C : RiemannianCover.{u, v} n M, C.IsHyperbolic

variable [CompactSpace M] (b : M)

theorem flat_obstruction (h :
    ¬ Group.QuasiIsometricTo (FundamentalGroup M b) (EuclideanSpace ℝ (Fin n)) ∨
    ¬ Group.QuasiIsometric (FundamentalGroup M b) (IntLattice.Lattice n)) :
    ¬ AdmitsFlat.{u, v} M n := by
  rintro ⟨m, he, C, hc⟩
  subst τ
  exact h.elim (fun hn ↦ hn (C.flat_comparison hc b).1) (fun hn ↦ hn (C.flat_comparison hc b).2)

theorem hyperbolic_obstruction
    (h : ¬ Group.QuasiIsometricTo (FundamentalGroup M b) (HyperbolicSpace n)) :
    ¬ AdmitsHyperbolic.{u, v} M n := by
  rintro ⟨m, he, C, hc⟩
  subst τ
  exact h (C.hyperbolic_comparison hc b)

end Metric
