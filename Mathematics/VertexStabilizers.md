# When can two vertices have infinitely many common symmetries?

**Sources.** Martínez-Pedroza and Wise,
[Lemmas 2.1–2.2, pp. 480–481](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5),
prove finiteness of the common stabiliser of distinct vertices
in a fine graph with finite edge stabilisers. They bound the possible
translates of a path. We bound the possible images of its first step.
For the subgroup application compare Peterson and Thom,
[§5.1, Lemma 5.2](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=19),
on weak q-normality for countable discrete groups.

## A finite interval suffices

Let $G$ act by automorphisms on a connected simple graph. Suppose
that for each adjacent pair only finitely many elements fix both
endpoints. Elements interchanging the endpoints are allowed.
For distinct vertices $x,y$, consider the interval
$$
I(x,y)=\{z:d(x,z)+d(z,y)=d(x,y)\}.
$$
If this one interval is finite, so is $G_x\cap G_y$.

Choose a shortest walk from $x$ to $y$ and call its first neighbour
$w$. An element fixing both endpoints sends $w$ into $I(x,y)$.
For each possible image $z$, all elements sending $(x,w)$ to
$(x,z)$ form either the empty set or a coset of the finite
stabiliser of $(x,w)$. The common stabiliser lies in a finite
union of these finite sets.

This works in [median graphs](Medians.md), including trees, by
[finiteness of intervals](ProductRay.md). It also works in an
infinite complete graph. Each interval between distinct vertices
has just two points, even though each edge lies in infinitely
many triangles, violating fineness.

## From a subgroup to the whole group

Suppose all intervals starting at $x$ are finite. If a
[q-normal subgroup](QNormalMap.md) $A$ fixes $x$, then **every**
element of $G$ fixes $x$. Indeed the elements $g$ with
$A\cap gAg^{-1}$ infinite generate $G$. That intersection fixes
both $x$ and $gx$, so every such generator fixes $x$.
The proof works for groups of any cardinality.

The interval condition matters. Take two poles and join each to
every element of $G=\mathbb Z\times\operatorname{Sym}(\{0,1\})$,
with no further edges. Let $G$ act on itself by left translation
and on the poles by its second factor. Each edge has trivial
stabiliser. The pole stabiliser contains the infinite normal first
factor and is q-normal, yet the poles can be interchanged. Every
element of the group side lies on a shortest path between them.

## Lean

[VertexStabilizers](../GGT/GroupAction/VertexStabilizers.lean)
proves `SimpleGraph.Connected.finite_stabilizer_inf` and
`SimpleGraph.Connected.fixed_of_qNormal` using the ordered pair
action. The [two-pole tests](../GGTTest/GroupAction/TwoPoles.lean)
check the graph, action, stabilisers, infinite interval and failure
of a global fixed pole. See the [HNN application](HNNOverlap.md).
