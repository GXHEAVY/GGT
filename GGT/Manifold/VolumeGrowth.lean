/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.OrbitPacking
public import GGT.Growth.Type
public import GGT.Manifold.Models
public import GGT.Manifold.Volume

/-!
# Volume growth of Riemannian universal covers

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143).
We compare the metric volume of closed balls at every centre with word growth
at every basepoint and for every finite generating family.
-/

@[expose] public section

noncomputable section

open Metric Group MeasureTheory GrowthFunction Manifold

namespace Metric

namespace IsUniversalCover

variable {E M : Type*} [MetricSpace E] [MetricSpace M] [LocallyCompactSpace E]
  [LocallyPathConnectedSpace E] [CompactSpace M] {p : E → M}
  (hp : IsUniversalCover p) (hl : HasLengthMetric E)

include hp hl

theorem fundamental_fg (b : M) : FG (FundamentalGroup M b) := by
  obtain ⟨z, hz⟩ := hp.onto b
  exact (fundamental_orbit.{0} hp hl (b := b) ⟨z, hz⟩).1

theorem proper : ProperSpace E := by
  have := hp.simplyConnected
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  let b := p x
  let a := hp.deckEquiv (b := b) ⟨x, rfl⟩
  let := MulAction.compHom E a.toMonoidHom
  have hq : IsQuotientCoveringMap p (FundamentalGroup M b) :=
    (hp.covering.deck_quotient hp.onto).reindex a
  have := hq.compact_orbits
  have := hq.isometric_action hl hp.localIsometry
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (hp.fundamental_fg hl b)
  exact proper_of_orbit P x ((hp.fundamental_orbit hl (b := b) ⟨x, rfl⟩).2 P x)

theorem metric_volume_growth [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (n : ℕ) [IsLocallyFiniteMeasure (riemannianVolume n E)]
    [Measure.IsOpenPosMeasure (riemannianVolume n E)] (x : E) (b : M)
    {ι : Type*} [Finite ι] (P : Generators (FundamentalGroup M b) ι) :
    (volumeGrowth (riemannianVolume n E) x).type = (step P.wordGrowth_mono).type := by
  have := hp.simplyConnected
  obtain ⟨z, hz⟩ := hp.onto b
  let a := hp.deckEquiv (b := b) ⟨z, hz⟩
  let := MulAction.compHom E a.toMonoidHom
  have hq : IsQuotientCoveringMap p (FundamentalGroup M b) :=
    (hp.covering.deck_quotient hp.onto).reindex a
  have := hq.isometric_action hl hp.localIsometry
  have : SMulInvariantMeasure (FundamentalGroup M b) E (riemannianVolume n E) := by
    unfold riemannianVolume
    infer_instance
  exact hq.volumeGrowth_type x _ P ((hp.fundamental_orbit hl (b := b) ⟨z, hz⟩).2 P x)

end IsUniversalCover

namespace RiemannianCover

variable {M : Type*} [MetricSpace M] [CompactSpace M] {n : ℕ} (C : RiemannianCover n M)

instance : LocallyCompactSpace C.space :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) C.space

instance : LocallyPathConnectedSpace C.space :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) C.space

omit [CompactSpace M] in
theorem lengthMetric : HasLengthMetric C.space :=
  IsRiemannianManifold.hasLengthMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) C.space

include C in
theorem fundamental_fg (b : M) : FG (FundamentalGroup M b) :=
  C.cover.fundamental_fg C.lengthMetric b

instance : ProperSpace C.space := C.cover.proper C.lengthMetric

instance : MeasurableSpace C.space := borel C.space

instance : BorelSpace C.space := ⟨rfl⟩

omit [CompactSpace M] in
theorem volume_properties :
    IsLocallyFiniteMeasure (riemannianVolume n C.space) ∧
      Measure.IsOpenPosMeasure (riemannianVolume n C.space) := by
  simpa using riemannianVolume_locallyFinite_openPos 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) C.space

instance : IsLocallyFiniteMeasure (riemannianVolume n C.space) := C.volume_properties.1

instance : Measure.IsOpenPosMeasure (riemannianVolume n C.space) := C.volume_properties.2

/-- The nondecreasing real-radius growth function at a specified centre. -/
def ballVolumes (x : C.space) : GrowthFunction := volumeGrowth (riemannianVolume n C.space) x

theorem ballVolumes_type (x : C.space) (b : M) {ι : Type*} [Finite ι]
    (P : Generators (FundamentalGroup M b) ι) :
    (C.ballVolumes x).type = (step P.wordGrowth_mono).type :=
  C.cover.metric_volume_growth C.lengthMetric n x b P

theorem ballVolumes_growthType (x : C.space) (b : M) :
    let := C.fundamental_fg b
    (C.ballVolumes x).type = Group.growthType (FundamentalGroup M b) := by
  let := C.fundamental_fg b
  obtain ⟨_, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.mp (C.fundamental_fg b)
  exact (C.ballVolumes_type x b P).trans P.growthType_eq.symm

end RiemannianCover

end Metric
