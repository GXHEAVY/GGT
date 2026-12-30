# Which directions outside balls arise from Gromov sequences?

**Sources.** Buckley and Falk, [§2, pp. 3–4](https://archive.maths.nuim.ie/staff/sbuckley/Papers/CAT0_natural.pdf#page=3),
give the sequence condition and recall the map to ends. We use
vertex components after deleting closed balls in a connected graph.
Chalopin, Chepoi, Hirai and Osajda,
[§2.2.2.1, before Lemma 2.8](https://arxiv.org/pdf/1409.3892#page=23),
call a graph modular when every triple has a median. We use this
condition to recover a geodesic.

## The product test

Fix a vertex $o$. For vertices $x,y$ write

$$
(x|y)_o=\frac{d(o,x)+d(o,y)-d(x,y)}{2}.
$$

A Gromov sequence $r$ satisfies $(r(i)|r(j))_o\to\infty$
as **both** indices tend to infinity. The same threshold must work
for every pair of sufficiently late indices. Lean tests all natural
thresholds after multiplying the inequality by two. We prove this
equivalent to testing all real thresholds with Mathlib's product.

Each sequence passing the test determines a unique
[ball direction](BallEnd.md). Indeed, if $z$ lies on a shortest path
between $x$ and $y$, adding the triangle inequalities through $z$
shows $(x|y)_o\le d(o,z)$. For each $k$ all sufficiently late terms
therefore lie in one component outside the closed ball of radius
$k$. Two tails always overlap, giving nesting and uniqueness.

Two Gromov sequences whose mixed products tend jointly to infinity give the
same direction by the same test. We work with these sequences directly.
For the quotient by the transitive closure see [boundary classes](ProductBoundary.md).

## Recovering a ray

Suppose also that the graph is **modular** and that every vertex
interval $I(x,y)$ is finite. A direction arises from a Gromov sequence
exactly when it contains a [geodesic ray from the basepoint](Visible.md).
One implication follows by taking the ray itself, since the product
of two of its vertices is the smaller index.

For the converse, fix an ultrafilter on the indices containing every
tail. Call a set of indices large when it belongs to this ultrafilter.
Start at $o$. Keep the current vertex $x$ in $I(o,r(j))$ for a
large set of indices $j$.

Choose a sufficiently late term $y$ satisfying that condition and
such that $(y|r(j))_o>d(o,x)$ for all sufficiently late $j$. For a
large set of such $j$, put $z=r(j)$ and take a median of $x,y,z$.
It differs from $x$, since $x$ cannot lie in $I(y,z)$ by the product
bound. Take a step from $x$ towards this median. The step is on a
shortest path towards both $y$ and $z$, so it increases distance to
$o$ by one and stays in $I(o,z)$.

All candidate steps lie in the fixed finite interval $I(x,y)$.
One of them therefore works on a large set of indices. Repeating
gives a geodesic ray. Each ray vertex lies in $I(o,r(j))$ for
arbitrarily late $j$. Its product with such a term equals its radius.
Hence once past radius $k$ the ray lies in the selected component.

## Examples and limits

* A [median graph](Medians.md) has finite intervals even at infinite
  degree. Its canonical wall coordinates based at $x$ embed $I(x,y)$
  into the subsets of the finite set of walls separating $x$ and $y$.
* In the complete bipartite graph $K_{2,3}$, the three vertices on
  the larger side have both vertices on the smaller side as medians.
  The graph is modular. This finite example distinguishes the
  hypotheses and has no escaping sequence.
* In the [interval chain](CliqueSpeed.md), the quasi-isometric ray
  cannot be a Gromov sequence because its direction has no geodesic
  representative. [Thin triangles](MorseRay.md) exclude this behaviour.

## Lean results

[ProductEnd](../GGT/Ends/ProductEnd.lean) defines
`SimpleGraph.SharesProducts` and `IsGromovSequence`. Use
`Connected.sharesProducts_iff`, `IsGromovSequence.exists_ballEnd`
and `SharesProducts.ballEnd_eq`.
[ProductRay](../GGT/Ends/ProductRay.lean) proves
`IsMedianGraph.finite_vertexInterval`, `Connected.common_step`,
`IsGromovSequence.extract_ray` and `BallEnd.visible_iff_gromov`.
The [sequence tests](../GGTTest/Ends/ProductTest.lean) apply these
comparisons. The [finite test](../GGTTest/Ends/ModularTest.lean)
proves a distance formula and checks all 125 ordered triples in Lean.
