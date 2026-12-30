# Which projections detect accumulation at infinity?

**Sources.** Dey and Kapovich, [§2.5, Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
give the criterion for arbitrary sequences in a hyperbolic group
with a fixed nearest map. Here we work with locally finite graphs
and allow separate approximate choices. For the example we use
Löh's [Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55)
on free Cayley trees.

## The input can come back

In a connected locally finite graph with uniformly thin triangles
fix a basepoint $o$, a [quasiconvex](Quasiconvex.md) nonempty set
$S$ and **any** sequence $r$. Choose $v_i\in S$ minimising distance
from $r_i$ up to a fixed additive error $A$.

The projections $v_i$ are unbounded if and only if some strictly
increasing sequence of indices selects a Gromov subsequence of $r$
whose [class has a representative in $S$](LimitSet.md).
The subsequence itself may never enter $S$. For example in the
three-rail graph move along the third rail and project onto the
other two, as in the [nearest choice test](CoarseProjection.md).
One may insert a visit to the starting vertex between successive
steps. The whole input then fails the Gromov test.

## Why the projection works

Given a suitable input subsequence, apply the [Gromov input
criterion](CoarseProjection.md) at those indices. Conversely,
extract a [Gromov subsequence](ProperRay.md) from the unbounded
projections. Using the detour bound $B$ for these choices gives
$$
2(v_i|r_i)_o\ge 2d(o,v_i)-2d(o,v_0)-B.
$$
Along the selected indices the right hand side tends to infinity.
The diagonal product test gives joint divergence, so the input
at those indices is Gromov with the projected class.

For an arbitrary subset $T$ choose one approximate projection per
point of $T$. The projections are unbounded exactly when $T$ and
$S$ represent a common class. Indeed, if unbounded, pick points
of $T$ with projection distances exceeding successive integers
and apply the sequence result. For the converse start with a
representative in $T$. Only $S$ needs to be quasiconvex here.
See the [subgroup application](InfiniteIntersection.md).

## Distinct branches

Take the [free Cayley tree](FreeGroups.md) with a countably
infinite basis $a_0,a_1,\ldots$. The sequence $a_i^i$ has depth
$i$. For $i\ne j$ the distance between the terms is $i+j$.
Indeed, sending $a_i$ to one and every other letter of the basis
to minus one gives this lower bound, and the route via the identity
attains it. Products of distinct terms at the identity vanish.
Projection to the whole tree is the identity and is unbounded on
the sequence, but there is no Gromov subsequence. The graph has
thin triangles and infinite degree.

## Lean results

[Accumulation](../GGT/Ends/Accumulation.lean) defines
`SimpleGraph.AccumulatesIn` and proves
`IsQuasiconvex.accumulates_iff` and `common_iff_unbounded`.
The [branch test](../GGTTest/Ends/TipTest.lean) proves the
distance lower bound and failure of the subsequence criterion.
