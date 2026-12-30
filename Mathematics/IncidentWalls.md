# Which walls touch a vertex?

**Source.** Cashen, [Proposition 1.3.38, pp. 191–192](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
and [Lemmas 1.3.45–46, pp. 193–194](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=193),
identifies the wall of an edge and characterises the halfspaces at
a vertex. We use the first step towards a gate to prove minimality.

Fix a vertex $v$ of a [median graph](Medians.md). A halfspace $H$
is a set of vertices such that it and its complement are convex.
Every shortest path between vertices on the same side stays there.
The two sides together form a wall.

Each neighbour $w$ of $v$ gives a different halfspace

$$
S(v,w)=\{x:d(x,v)<d(x,w)\}.
$$

These are exactly the halfspaces whose [inner boundary](GateImage.md)
contains $v$. Equivalently, they are the **inclusion-minimal proper
halfspaces containing** $v$. Here proper means the opposite side is
nonempty. Minimal means there is no strictly smaller halfspace
containing $v$. Several minimal choices can occur at the same vertex.

For example, in the square grid the edge from $(0,j)$ to $(1,j)$
selects the halfspace $x\le 0$. It is minimal at every $(0,j)$.
At $(-1,j)$ the smaller halfspace $x\le -1$ is available.

## Why one edge determines both sides

The [semicube construction](MedianTest.md) gives exact wall coordinates
on any median graph. The two endpoints of an edge differ in one
coordinate. Agreeing with $v$ there is precisely the condition for
membership in $S(v,w)$, so it is a halfspace.

Every vertex $x$ is one step nearer one endpoint than the other.
If it is nearer $v$, some shortest path from $x$ to $w$ passes
through $v$. For any halfspace separating the endpoints, convexity
of the side containing $w$ prevents $x$ from lying on that side.
Interchanging the endpoints settles the other case. Thus $S(v,w)$
is the unique halfspace containing $v$ and excluding $w$. Its
complement is the other side of the wall.

If $v$ lies in the inner boundary of $H$, take a neighbour outside.
This neighbour is a nearest point of the opposite side, so it is
the unique [gate](Gates.md) there. This gives the inverse of the
map from neighbours to halfspaces.

## Why the smallest sides touch the vertex

A smaller halfspace containing $v$ and contained in $S(v,w)$ would
still separate the same edge. Uniqueness forces equality.

Conversely, take any proper halfspace $H$ containing $v$. Let $a$ be
the gate from $v$ to the opposite side and take the first step $w$
of a shortest path from $v$ to $a$. For every $x$ outside $H$, that
path can be extended to a shortest path to $x$, by the gate identity.
Thus $x$ is nearer $w$ than $v$, giving $S(v,w)\subseteq H$.
If $H$ is minimal it must be this semicube.

Cashen's [pocset convention, Definition 1.2.1, p. 174](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=174)
makes opposite sides incomparable. Our convexity definition also
allows the empty and full sides. On a one-vertex graph the full side
is minimal among all halfspaces containing the vertex and its
boundary is empty. This explains the properness condition.
In the [dual graph construction](WallDual.md), a related step minimises
among the finitely many choices on which two vertices disagree.

## Lean declarations

In [IncidentWalls](../GGT/Metric/IncidentWalls.lean), use
`IsMedianGraph.unique_halfspace` for a single edge and
`IsMedianGraph.bijOn_semicube` for all neighbours of a vertex.
`IsHalfspace.gate_of_crossing` identifies the opposite endpoint.
`IsHalfspace.exists_semicube_subset` gives the first step used by
`IsHalfspace.minimal_iff_mem_innerBoundary`.
The [tests](../GGTTest/Metric/IncidentWalls.lean) prove the grid
criterion for arbitrary integer coordinates and the singleton exception.
