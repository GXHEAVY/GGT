# Which direction does an edge bound control?

**Source.** [Druţu and Kapovich, Exercise 9.40(2), p. 301](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=321)
asks about chains in a connected subcomplex. We use the
[unit edge metric of §2.3](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=47)
and [metric Lipschitz convention of §2.5.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=50).
The direction of the final estimate matters when the edge bound
is fixed.

Let $\rho$ count edges in a shortest path between vertices of a
connected graph. Let $f$ map its vertices to a pseudometric space
with distance $d$. For any $D\ge 0$ the following are equivalent.

* Every edge has endpoints whose images are at distance at most $D$.
* For every pair of vertices, $d(f(u),f(v))\le D\rho(u,v)$.

Along a shortest path each step costs at most $D$. Adding these
costs proves the estimate. Conversely, apply it to an edge.
The images also form a [chain of steps bounded by $D$](RipsChains.md),
even when some steps collapse. In a connected subgraph use paths
in that subgraph and its own graph distance.

## Why reversing the estimate needs care

Give the vertices of the path $0$–$1$–$2$ the metric $d$ in which
any two distinct vertices are one apart. Take $f$ to be the identity.
The edge bound $D_1=1$ works, so $d\le\rho$ on the vertices.
The last sentence of the linked exercise would give
$\rho\le D_1 d$ for this same bound. But $\rho(0,2)=2$ and
$d(0,2)=1$. The [Rips graph](RipsComplex.md) at scale one would
include the missing edge between the endpoints. The given path
need not contain that edge.

Here are the checks against the [metric cell complex assumptions](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=320).

* The inclusion of the vertices with metric $d$ into the
  [geometric graph](GraphRealisation.md) is a [quasi-isometry](QuasiIsometry.md).
  On vertices $d\le\rho\le 2d$. Each edge point is within one of a vertex.
* There are only three vertices and two edges. The bound $5+r$
  works for every cell count in a ball of radius $r\ge 0$.
* Edge diameters in $d$ are one. Distinct vertices are separated by one.

A larger constant can work. If the inclusion gives an upper bound
$\rho\le Ld+C$ with $C\ge 0$ and distinct vertices are separated
by $D_0>0$, then $\rho\le (L+C/D_0)d$. For unequal vertices use
$1\le d/D_0$, and equal vertices give zero on both sides.
This explains why the example only rules out using a prescribed
edge bound in the displayed direction. For the usual graph metric
on both sides the two distances agree.

## Lean declarations

In [the edge module](../GGT/Metric/EdgeBounds.lean),
`SimpleGraph.Reachable.proximityGraph` gives the chain and
`SimpleGraph.Connected.edge_bound_iff` gives the equivalence.
The [three-vertex test](../GGTTest/Metric/EdgeBounds.lean) proves
the comparison on vertices, the quasi-isometry into the realisation,
the edge bound and failure of the reversed inequality. The cell
counts above are by inspection. The formal argument starts with
a graph and assumes the required reachability. Passing from a
connected CW subcomplex to its connected one-skeleton is separate.
