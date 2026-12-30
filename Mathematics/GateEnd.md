# Can a projection change the direction without changing the end?

**Sources.** Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29)
and the [proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
describes projection to the closure of a convex set in the Roller
compactification. Bowditch, [Example 11.4 and Lemma 11.12.2](https://bhbowditch.com/papers/median-algebras.pdf#page=113),
gives the square grid example and explains approximation by finite
coordinate tests. We use these tests directly and compare graph ends
by deleting finite sets of vertices.

## Projecting north, east and northeast

In the integer grid project onto the horizontal axis. A vertex $(x,y)$
goes to $(x,0)$. For each axis and each integer $i$, record whether the
corresponding coordinate is greater than $i$. These two families of
coordinates are disjoint, as in
[Ovchinnikov, Example 6.1 and Corollary 6.1](https://arxiv.org/pdf/0704.0010#page=17).

A coordinate $+\infty$ means that every threshold test on that axis
answers yes. The [boundary choices](WallEnds.md) below give three outcomes.

| Starting choice | After projection | Effect |
| --- | --- | --- |
| North $(0,+\infty)$ | $(0,0)$ | A vertex |
| East $(+\infty,0)$ | $(+\infty,0)$ | A fixed choice |
| Northeast $(+\infty,+\infty)$ | $(+\infty,0)$ | A different boundary choice |

In the last row infinitely many answers change. Yet the two choices
give the same end of the grid. The grid has [only one end](Ends.md),
but the agreement holds even in graphs with many ends.

## The rule and its consequence

Let $D$ be a median graph with [exact wall coordinates](Walls.md) and
$S$ a nonempty interval-convex vertex set. A consistent choice requests
one side at each label, with a common vertex for any two requests.

**Keep a requested side if it meets $S$. Otherwise switch it.**
This is the [gate rule for vertices](GateWalls.md). To see why the
result is consistent even for a boundary choice, fix a finite list of
labels. By finite Helly, some vertex meets all the original requests on
that list. Its [gate](Gates.md) in $S$ then meets all the projected
requests on the list. A projected choice realised by a vertex is
realised in $S$. Indeed the gate of that vertex keeps every label,
since each answer has a witness in $S$.

**If the projection is still a boundary choice, it determines the same
end of $D$.** Write $p$ for the vertex projection. Given a finite
deletion $K$, enlarge it to $K\cup p(K)$. Choose a finite list of
labels whose projected sector lies in the component selected by the
projected choice after that enlargement. Every vertex $x$ meeting the
original requests on the list has its gate $p(x)$ in that component.

Every vertex on a shortest path from $x$ to $p(x)$ also has gate $p(x)$.
Indeed for each destination in $S$ the path can be extended to a shortest
path to that destination by the gate equation. If the path hit $K$,
then $p(x)$ would belong to $p(K)$. Thus $x$ lies with $p(x)$ in the
component after deleting just $K$. This proof works without local
finiteness. It concerns the ambient graph throughout.

## Which direction over an end?

A vertex set $A$ approaches a choice when every [finite sector](CubeEnd.md)
contains a point of $A$. In any median graph this implies that $A$ meets
every component selected by the corresponding end.

In a **locally finite** median graph the converse holds with a choice
of direction. Given an end $e$, the set $A$ meets every component
selected by $e$ if and only if it approaches **some** boundary choice
over $e$. For each finite cut choose a point of $A$ in the specified
component. As in [the construction of boundary choices](WallEnds.md),
take a single ultrafilter containing all tails of the directed set of
cuts. The selected coordinate answers hold together on every finite
list along this ultrafilter. Finite degree isolates each vertex by
finitely many labels, so the limiting choice cannot be a vertex.
It gives $e$ and each sector contains one of the chosen points.

The axis meets every component selected by the grid end, yet it misses
the northern request $y>0$. The [infinite cube](CubeEnd.md) shows why
even existence can fail in infinite degree. For the property to hold
for **every** approaching set, the exact obstruction is
[domination of the end](Undominated.md). For a nonempty convex set
$S$, approach to a particular boundary choice is equivalent to fixing
it under the projection, by the finite-list argument above.

## Lean results

* [WallEnd](../GGT/Ends/WallEnd.lean) defines `Adherent` and
  proves `exists_adherent_iff` in `SimpleGraph.WallDual.Boundary`.
* [GateEnd](../GGT/Ends/GateEnd.lean) proves `gateRow_vertex`,
  `gateRow_finite`, `gateRow_consistent` and `gateRow_eq_vertex` in
  `SimpleGraph.WallDual`. Use `Boundary.gateRow_fixed_iff`,
  `Boundary.toEnd_gateRow` and `Boundary.exists_fixed_iff` for the end tests.
* [WallProduct](../GGT/Ends/WallProduct.lean) combines exact wall maps
  and proves `gateRow_product` for nonempty factors. This formula for
  rows is algebraic. The geometric interpretation uses convexity.
* [GridGateEnd](../GGT/Examples/GridGateEnd.lean) proves the three rows
  of the table. The [tests](../GGTTest/Ends/GateEnd.lean) check the
  common end, the missed direction and the infinite cube.
