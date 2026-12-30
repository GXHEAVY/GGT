# When does the subgroup intersection carry the common classes?

**Sources.** Minasyan, [Lemma 9.1, pp. 42–43](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
credits Swenson's Theorem 8 for the limit set intersection theorem.
See also [Definition 3.1](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=15)
and [Lemma 3.9](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=19)
there for the all-geodesics convention and the intersection theorem
of Short. Hruska, [Proposition 9.4, pp. 34–35](https://arxiv.org/pdf/0801.4596#page=34),
treats neighbourhoods of cosets in a proper left invariant metric.
Here we work with subgroups in a Cayley graph.

## Two intersections

Give a group $G$ a finite generating family and use its undirected
Cayley graph. Let $H,K$ be subgroups.

* Suppose every vertex on every shortest path joining two points
  of $H$ is within $Q$ of $H$, and similarly with $R$ for $K$.
  Then $H\cap K$ has the same property with some uniform bound.
  This requires no hyperbolicity.
* Suppose the graph has uniformly [thin triangles](Hyperbolicity.md)
  and both subgroups are [quasiconvex](Quasiconvex.md), using
  one shortest path per pair. Then $H\cap K$ is quasiconvex and
  $\Lambda(H\cap K)=\Lambda(H)\cap\Lambda(K)$. Here $\Lambda$
  denotes [ambient sequence classes](LimitSet.md) at any fixed
  basepoint with representatives in the indicated subset, as in
  [Minasyan, Definition 5.3](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=25).

We measure distance at vertices. For shortest paths between
vertices in the metric graph with unit edges, a vertex bound
of $Q$ gives a bound of $Q+1/2$ including edge interiors.
These two path conventions agree up to constants in a graph with
$C$-thin triangles. If one shortest path works with bound $Q$,
take a triangle whose other two sides are that path and a constant
path at its endpoint. Every vertex between the endpoints is
within $C$ of the chosen path, giving bound $C+Q$.

## The finite list of displacements

If $z$ is within $Q$ of $a\in H$ and within $R$ of $b\in K$,
then $g=a^{-1}b$ belongs to the [finite word ball](SchreierBalls.md)
of radius $Q+R$. For each displacement that occurs choose one
$x_g\in H$ with $x_g g\in K$. The identity
$$
a x_g^{-1}=b(x_g g)^{-1}
$$
gives a point of $H\cap K$ within $Q+|x_g|$ of $z$. The finitely
many choices give a uniform bound depending on both subgroups
as well as the radii and generating family.

Apply this to each vertex between endpoints in $H\cap K$ to get
the first assertion. For the boundary assertion use the
[common neighbourhood test](LimitIntersection.md) with the radii
there. Replace the terms of a representative in both neighbourhoods
by the nearby points of $H\cap K$. Bounded replacement preserves
the class. The reverse inclusion follows from containment.

## An infinite generating set

On $\mathbb Z^2$ take the generator $(1,0)$ and all nonzero
vertical vectors. Edges can be traversed backwards. The graph
is the product of the line with an infinite complete graph.
Projection to the line changes distances by at most one, and the
graph has uniformly thin triangles. Every vertex is within one of
the horizontal subgroup and within one of the diagonal subgroup.
Thus both are quasiconvex and both represent the class of
$(n,0)$. Their intersection is trivial and carries no class.
The abstract group itself is finitely generated. The distances
here come from the infinite generating set.

## Lean results

[SubgroupLimit](../GGT/Ends/SubgroupLimit.lean) proves
`Group.Generators.near_inf` and `represented_inf_iff`.
[QuasiconvexInf](../GGT/Ends/QuasiconvexInf.lean) defines
`SimpleGraph.IsIntervalQuasiconvex` and proves
`IsQuasiconvex.interval`, `intervalQuasiconvex_inf` and
`quasiconvex_inf`. The [example](../GGTTest/Ends/IntersectionTest.lean)
checks the additive Cayley graph, thinness and a common class
missing from the intersection.
