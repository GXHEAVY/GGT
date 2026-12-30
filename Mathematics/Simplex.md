# Which choices of sides occur in a simplex graph?

**Source.** Bandelt and van de Vel,
[§2.1 and Proposition 2.2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
construct the simplex graph of an arbitrary graph and describe
its metric and medians. We also calculate its boundary choices.

## Finite cliques as vertices

Given a simple graph $G$, take its finite cliques, including the
empty clique, as vertices. Join two when they differ by adding or
removing one point. The source allows equality in the edge convention.
We use distinct endpoints as required for a simple graph.

The distance between cliques $A$ and $B$ is the size of their
symmetric difference. At least that many changes are needed in the
[finite-subset cube](MedianDepth.md). Delete down to the intersection
and then insert the missing points of $B$. Each intermediate subset
is a clique, so the lower bound is attained.

Use one wall for membership of each point of $G$. This gives exact
wall coordinates by the distance calculation. The coordinate majority
of three cliques is a clique, since any two majority points occur
together in at least one input. Thus the simplex graph is
[median](Medians.md).

## Infinite cliques as directions

Record the chosen positive labels as a subset $S$ of the vertices of
$G$. Pairwise consistency is exactly the condition that $S$ be a
clique. Indeed, two distinct positive labels must be adjacent to
occur together. Conversely the intersection of $S$ with any two
labels is itself a finite clique and realises both requested bits.
The choice comes from a vertex exactly when this clique $S$ is
finite. Hence the [wall boundary](WallEnds.md) consists of the
infinite cliques.

For an infinite complete graph every infinite subset qualifies.
For a locally finite graph no infinite clique is possible, since
all its points except one would be neighbours of that one.
Local finiteness here concerns $G$. The empty clique in its simplex
graph is adjacent to every singleton. The
[growing cliques example](CliqueChain.md) uses this distinction.

## Lean results

[Simplex](../GGT/Metric/Simplex.lean) defines `Vertex`, `graph` and
`row` in `SimpleGraph.Simplex`. Use `distance`, `walls`, `median`,
`consistent_iff`, `boundary_iff` and `boundary_empty_of_locallyFinite`.
The [tests](../GGTTest/Ends/WallBall.lean) include the complete graph
on the natural numbers.
