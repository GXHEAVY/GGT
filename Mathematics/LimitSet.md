# Which classes have representatives in the image?

**Sources.** Compare Dey and Kapovich's accumulation sets,
[§2.5, pp. 10–11](https://arxiv.org/pdf/2301.02354v3#page=10),
and Gouëzel's boundary maps, [§16, pp. 105–109](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105).
We ask about ambient sequence classes with representatives
in a specified subset. There is no topology in this test.

## Passing to an image

Let $f:D\to E$ be a quasi-isometric embedding between connected
graphs. Assume $E$ has uniformly thin triangles. Choose basepoints
independently. For every subset $S$ of $D$ and every ambient
[Gromov class](ProductBoundary.md) $x$ of $D$, the following
conditions are equivalent.

* Some representative of $x$ lies entirely in $S$.
* Some representative of the [image class](BoundaryMap.md)
  lies entirely in $f(S)$.

One direction applies $f$ termwise. In the other direction,
choose a preimage in $S$ for each term of the given representative.
Reflection of the product test makes this a Gromov sequence.
Injectivity on classes shows that the chosen lift represents $x$.
This argument requires neither injectivity on vertices nor
quasiconvexity of $S$.

If $S$ is [quasiconvex](Quasiconvex.md), then so is its image.
For nonempty quasiconvex $S$ the first condition can therefore be tested
by taking any representative of $x$, applying $f$, then making
[approximate nearest choices](CoarseProjection.md) in $f(S)$
with a fixed additive error. Check whether these choices are
unbounded. No comparison of individual nearest points in the
two graphs is needed.

## Changing the subset

Even without thin triangles, if every point of $S$ is within a
fixed distance $K$ of $T$, every class represented in $S$ is
represented in $T$. Replace each term by such a nearby point.
The product changes by at most $2K$ when both inputs move by
at most $K$. This proves divergence for the replacement and for
the mixed test. In particular subsets at finite Hausdorff distance
give the same classes. For example, in the product of a line and
a triangle any one rail represents every ambient class.

## Lean results

[LimitSet](../GGT/Ends/LimitSet.lean) proves
`SimpleGraph.GromovBoundary.Represented.of_near`,
`represented_image_iff` and `projected_image_iff`.
The [rail test](../GGTTest/Ends/ProjectionTest.lean) instantiates
both image comparisons with the identity. The choice $(i+1,0)$
from $(i,2)$ has distance two instead of the minimum one.
