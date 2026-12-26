# Counting translates and measuring balls

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143)
gives the packing and covering argument. For the metric definition of
Riemannian volume see Chi and Yun, *Gromov-Hausdorff Topology and Its
Applications to Riemannian Manifolds*, [§2.3, p. 42](https://rim.math.snu.ac.kr/data/file/Rim_LectureNotes/0f4265f3cb3b7b8d16f15702948b40ae_tAyf10Wb_067c3b7e61973929e5c733012226942fa36a340d.pdf#page=48).

For a compact base with an n-dimensional Riemannian universal cover, choose
any centre x upstairs and any finite generating family of the fundamental
group. The [volumes of the closed balls](../GGT/Manifold/VolumeGrowth.lean)
about x have exactly the [growth type](GrowthTypes.md) of the word balls.
Both functions use nonnegative real radii, taking the integer part for word
length. In particular the type is independent of the centre.

## Which volume?

We use [n-dimensional Hausdorff measure](../GGT/Manifold/Volume.lean)
normalised to agree with Lebesgue volume on Euclidean n-space. Lean checks
the normalisation via uniqueness of Haar measure. This takes the intrinsic
metric definition of Riemannian volume. The equivalence with the integral
of the coordinate volume density is not proved here.

The cover has a differentiable atlas and a continuous Riemannian bundle.
Bounds on the derivative of an [inverse chart](../GGT/Manifold/InverseChart.lean)
control lengths of straight segments mapped back to the manifold. This gives
a Lipschitz image of a bounded set containing a neighbourhood of each point,
hence local finiteness. For the [forward chart](../GGT/Manifold/ForwardChart.lean)
we take two points sufficiently near the centre. A curve shorter than twice
their distance stays where the chart derivative is bounded. The resulting
Lipschitz estimate implies that an open neighbourhood of zero measure would
give a Euclidean neighbourhood of zero measure. Both arguments adapt
Sébastien Gouëzel's [Mathlib estimates](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L324-L524)
to pairs of points. Isometries preserve Hausdorff measure.

## Why the growth rates agree

The [orbit map](UniversalCovers.md) controls distances in both directions.

* For the [upper bound](../GGT/Growth/OrbitCover.lean), choose a compact set
  meeting all orbits. A translate meeting the ball of radius r has its
  translating element in a word ball of radius Ar + B. The finitely many
  corresponding translates cover the ball. This proves compactness of the
  closed ball and bounds its volume by the count times one fixed volume.
* For the [lower bound](../GGT/Growth/OrbitPacking.lean), choose a small
  open ball at x whose translates are disjoint. The translates indexed by
  a word ball of radius r lie in a metric ball of radius Cr + D. Each has
  the same positive volume, giving the reverse comparison.

For example, on a circle of circumference one the real line cover has
ball volume 2r and its integer translates give word balls of size
2⌊r⌋ + 1 for the unit generator. The [public checks](../GGTTest/Manifold/VolumeGrowth.lean)
recover both inequalities and compare arbitrary centres.
