# Do two quasiconvex subgroups have infinite intersection?

**Sources.** Minasyan, [Lemma 5.3(a)](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=26)
and [Lemma 9.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
records the finiteness and intersection properties of limit sets.
Dey and Kapovich, [Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11)
and the [proof of Proposition 2.14](https://arxiv.org/pdf/2301.02354v3#page=18),
use projections to detect accumulation and deduce bounded projections
from disjoint limit sets in an amalgam. We combine these tests
for a pair of subgroups.

## The criterion

Let $G$ have a finite generating family whose undirected Cayley
graph has uniformly thin triangles. Suppose $H,K$ are
[quasiconvex subgroups](SubgroupLimit.md). For every $h\in H$
choose $p(h)\in K$ minimising distance from $h$ up to a fixed
additive error $A$. The following are equivalent.

* The intersection $H\cap K$ is infinite.
* $H$ and $K$ represent a common ambient Gromov class.
* The distances from a fixed vertex to $p(h)$ for $h\in H$
  are unbounded.

The third test ranges over the whole subgroup. For example with
$H=K=G$ an infinite free group on two generators, the identity
projection is unbounded along powers of a generator but bounded on
a constant sequence. The equivalence is a mathematical criterion.
It supplies no finite stopping rule for searching the subgroup.

## Proof

In any connected locally finite graph an infinite subset $S$
represents some class. Pick a point of $S$ outside each successive
finite ball. [Extraction](ProperRay.md) gives a Gromov subsequence.
Conversely the diagonal product of a Gromov sequence with itself
is its distance from the basepoint and hence tends to infinity.
A finite set cannot contain a representative.

Apply this observation to $H\cap K$. The [intersection formula](SubgroupLimit.md)
identifies its classes with the common classes. The
[projection criterion](Accumulation.md) for the two subsets
then gives the third condition. The finite generating family gives
local finiteness and the finite word balls used in the intersection
formula. The [infinite generating set example](SubgroupLimit.md#an-infinite-generating-set)
shows the first two conditions can disagree if this hypothesis
is removed.

## Lean results

[InfiniteIntersection](../GGT/Ends/InfiniteIntersection.lean) proves
`SimpleGraph.Connected.infinite_iff_represented`,
`Group.Generators.infinite_inf_iff_common` and
`infinite_inf_iff_unbounded`. The [free group test](../GGTTest/Ends/TipTest.lean)
uses the identity projection on the whole group.
