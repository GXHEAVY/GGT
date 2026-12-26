# When does growth force degree zero?

[Löh, Corollary 5.2.16, p. 137](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145)
states an obstruction to maps of nonzero degree. Its proof uses exponential
growth of the target cover, which requires **dimension at least two**.
The printed statement omits this restriction.

Fix an oriented closed connected hyperbolic target of dimension $n$.
Consider all oriented closed connected Riemannian sources of that dimension
whose universal covers have polynomial or intermediate volume growth.
Every continuous map from every such source has degree zero **if and only
if** $n ≥ 2$, by [`obstruction_iff`](../GGT/Degree/Threshold.lean).
The quantifier over sources matters. In low dimensions it suffices to take
the target itself as source.

Lean takes both [cohomological orientations](Degree.md) and
[Riemannian universal covers](UniversalCovers.md) as inputs. Hyperbolicity
means the given target cover is isometric to the [model space](ManifoldModels.md).
For $n ≥ 2$, [`degree_zero_of_hyperbolic`](../GGT/Degree/Hyperbolic.lean)
needs only one centre in the source cover at which the volume growth
is nonexponential.

## Why there are exponentially many points

At height one in upper half-space, vary just one horizontal coordinate.
Points whose coordinates differ by $s$ have distance $D$ satisfying
$2\cosh D = s^2 + 2$. Choose a spacing $K$ large enough that adjacent
points are farther apart than the additive error of a quasi-isometry to
the fundamental group. At coordinates $iK$ for $0 ≤ i ≤ ⌊e^r⌋$ we have
more than $e^r$ such points, all within distance $2r+K^2+2$ of the first.
This is the [packing estimate](../GGT/Manifold/HyperbolicPacking.lean).

The points remain distinct in a word ball with radius bounded by an affine
function of $r$. Word growth is at most exponential by submultiplicativity,
so the [volume comparison](VolumeGrowth.md) gives
[exponential growth upstairs](../GGT/Manifold/HyperbolicGrowth.lean).
A map of [nonzero degree](Degree.md) would force the source cover to grow
at least as fast. Its volume growth is also bounded above by the exponential
class. Hence it is exponential, [excluding both proposed growth types](../GGT/Degree/Hyperbolic.lean).
This works at any centre and with any supplied cohomological orientations.

## The exceptions

[Löh, Definition 4.4.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
uses the universal covering model. There is no horizontal direction in
dimension one. Logarithmic height identifies the vertical line isometrically
with the real line. In dimension zero we take the model to be a point.
Both [low-dimensional models](../GGT/Manifold/LowDimension.lean) are
Euclidean. Their volume growth types are the linear and constant monomials,
respectively. In each case the identity has degree one.

For the [circle of circumference one](../GGT/Examples/CircleCover.lean)
the covering projection is reduction modulo one. On any open interval of
length one half it preserves distances. The calculation applies to any
supplied orientation of the circle. The [point counterexample](../GGT/Degree/LowDimension.lean)
includes an [explicit orientation](../GGT/Degree/Point.lean).
[Importing examples](../GGTTest/Degree/Hyperbolic.lean) check the obstruction
and the two exceptions.
