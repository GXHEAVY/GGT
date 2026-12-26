# The fundamental group seen from upstairs

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
compares the fundamental group of a closed connected nonempty Riemannian
manifold with its Riemannian universal cover. We prove the comparison using
almost shortest paths.

## What is given?

[Metric.IsUniversalCover](../GGT/Manifold/UniversalCover.lean) takes a
surjective covering projection from a simply connected metric space. We use
the metric definition of a locally isometric covering. Around every point
upstairs there is an open set on which projection preserves distances
between all pairs of points. The theorem takes such a cover as input.
It does not construct the lifted metric from a tensor on the base.

Compactness of the base and a finite-dimensional Riemannian manifold
upstairs suffice. The distances upstairs are induced by the Riemannian metric
in the sense of Mathlib's `IsRiemannianManifold`. A basepoint and a lift
identify the fundamental group with the deck group. For **any** point
upstairs and any finite generating family, the resulting orbit map is a
quasi-isometry. The theorem also proves finite generation. For example, for
the covering of a circle of circumference one by the real line the orbit
of any real point is a translate of the integers.

## Why it works

1. [Lift the projection through itself](../GGT/Manifold/Deck.lean) to move
   between two points of a fibre. Lifting in reverse gives an inverse by
   uniqueness. A deck transformation is determined by one value. Mathlib's
   monodromy equivalence gives the opposite deck group, so we compose with
   inversion to obtain a left action.
2. [Near a pair of points](../GGT/Manifold/CoverAction.lean), either their
   projections can be separated or the points are related by a unique deck
   transformation. In the latter case use disjoint sheets. Compactness now
   bounds the number of translates carrying one compact set into contact
   with another. The orbit space is compact since it is a continuous image
   of the compact base.
3. [Riemannian path lengths](../GGT/Manifold/Length.lean) give continuous
   curves of length at most the distance plus any positive error. Subdivide
   the interval into pieces small enough for a local isometry to preserve
   endpoint distances. Adding up bounds the distance between the images
   by the length. Letting the error shrink proves that local isometries are
   nonexpanding. Apply this to deck transformations and their inverses.
4. [Choose points by distance from the start](../GGT/Metric/LengthMetric.lean)
   on an almost shortest curve. The triangle inequality bounds distances
   below by parameter differences. The excess of any subarc over this
   difference is at most the total error. This gives quasi-geodesics with
   arbitrarily small error, even if several choices are possible.
5. [Choose the error small enough](../GGT/Manifold/MetricCover.lean) that
   a compact set meeting all orbits has compact closed thickening at twice
   that scale. Proper discontinuity makes the overlaps finite. The
   [metric Švarc–Milnor theorem](MetricSvarcMilnor.md) applies.

[Public checks](../GGTTest/Manifold/UniversalCover.lean) use the finite
generation and orbit conclusions separately.
The orbit comparison gives [obstructions to flat and hyperbolic models](ManifoldModels.md).
Counting translates of balls also relates [volume growth](VolumeGrowth.md)
upstairs to word growth in the fundamental group.
