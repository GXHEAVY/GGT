# When does one step bound connect a whole space?

**Sources.** [Druţu and Kapovich, Definition 9.29(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
give the chain condition for coarse connectedness.
[Corollary 9.36](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=320)
includes its invariance under quasi-isometry. Compare
[Cencelj, Dydak, Vavpetič and Virk, Definition 1.1](https://arxiv.org/pdf/0906.1372#page=3)
and [Corollary 6.3 and Proposition 6.4](https://arxiv.org/pdf/0906.1372#page=13).
We work with vertices and edges in degree zero.

A nonempty pseudometric space is **coarsely connected** if there
is a number $r\ge 0$ such that every pair of points can be joined
by a finite chain of steps of length at most $r$. The number of
steps can depend on the pair.

For instance, the squares $0,1,4,9,\ldots$ in the real line fail
this test. Given $r$, choose a natural number $n>r$. A chain from
$n^2$ to $(n+1)^2$ would have to cross a gap of $2n+1$ in one step.
No detour through other squares can help.

## Which graph?

Two distinct vertices form a [Rips face](RipsComplex.md) at scale
$r$ exactly when they are adjacent in the [proximity graph](GraphRealisation.md).
This graph is the one-skeleton. A chain allows repeated consecutive
vertices, which we can discard to make a walk. Thus the graph is
connected at some scale precisely when the space is coarsely
connected. Enlarging the scale retains every edge, so the same
holds at all sufficiently large scales.

The paragraph before Proposition 6.4 uses steps strictly smaller
than the bound. At scale one this excludes a step from zero to
one in the integers. Our convention includes it. For existence
of a scale the two conventions agree, since a closed bound of $r$
gives a strict bound of $r+1$.

On the vertex metric of a connected graph the one-skeleton at
a nonnegative integer radius is exactly the [graph power](DoubleRays.md)
at that radius. In particular radius one suffices. For any
nonempty quasi-geodesic space with constants $c,b$ the sampling
argument in the graph model gives a step bound of $2(b+1)$.

## Why coarse density suffices

Suppose $X$ is connected at scale $r$, and $f:X\to Y$ takes every
step of length at most $r$ to a step of length at most $t$. A
step may collapse to a point. If every point of $Y$ is within
$d$ of some image point, join two points of $Y$ as follows.

1. Choose an image point within $d$ of each endpoint.
2. Join their preimages in $X$ and apply $f$ to the chain.
3. Attach the two end steps.

The resulting bound is $\max(t,d)$. A [quasi-isometry](QuasiIsometry.md)
with upper estimate $A\,d_X+B$ permits $t=Ar+B$. Applying the
same argument to a quasi-inverse gives the converse.
This says nothing about loops or higher homotopy groups.

## Lean declarations

The [chain module](../GGT/Metric/RipsChains.lean) provides
`Metric.proximityGraph_adj_iff` for two-vertex faces and
`Metric.proximityGraph.reachable_iff` for chains as the reflexive
transitive closure of the step relation. The face comparison uses
decidable equality. Use `Metric.proximityGraph.connected_of_dense`
for the explicit bound and `Metric.QuasiIsometry.coarselyConnected_iff`
for invariance. The [tests](../GGTTest/Metric/RipsChains.lean)
cover the empty space, collapsed steps, graph vertices and the
gap argument for the squares.
