# When do choices of sides distinguish graph ends?

**Source.** Chen, Poulin, Tao and Tserunyan,
[§2.G, Definitions 2.56–2.57](https://arxiv.org/pdf/2308.13010v2#page=18)
and [Proposition 2.59 and Remark 2.60](https://arxiv.org/pdf/2308.13010v2#page=19),
give a homeomorphism for median graphs with finite hyperplanes.
It takes an ultrafilter on sets of finite boundary and restricts it
to convex halfspaces. Our map goes in the other direction, from
nonprincipal choices of sides to [graph ends](Ends.md) defined by
removing finite sets of vertices.

## The line

At each integer $i$, choose between $x > i$ and $x \le i$. Choosing
$x > i$ every time leaves no integer, although any two choices can be
met together. After removing any finite set of vertices, one of these
tails lies entirely in the component to the right. Choosing the opposite
sides gives the left end. Why can we tell them apart? Removing $i$ blocks
the only edge on which the answer at $i$ can change.

## Beyond the vertices

Let $D$ be a [median graph](Medians.md), connected by definition, with
[exact wall coordinates](Walls.md) $W$. At a vertex $x$ the set $W(x)$
records the labels whose positive side contains $x$. Each edge changes
one label, and distance counts differing labels.

Choose a side at every label. Require any two chosen sides to meet,
including a side paired with itself. Discard the choices realised by
vertices. The remaining choices form our **boundary**, the coordinate
version of the Roller boundary. We allow infinitely many differences
from a vertex. The [finite-change dual](WallDual.md) would leave us
with [only the vertices](GateWalls.md) here.

Every boundary choice determines an end. If every vertex has finite
degree, every end occurs. Under this same hypothesis the map is
**bijective exactly when**, for each label, some finite set of vertices
meets every edge that changes that label. Each label gets its own set.
There is no common size bound in the hypothesis.

To see the relation with finite hyperplanes, two distinct edges changing
the same label cannot share a vertex. Their other endpoints would have
identical wall coordinates, hence distance zero. So a finite cover here
amounts to finitely many edges changing the given label. Lean uses the
cover condition directly.

## How to find the component

A finite list of chosen sides cuts out a **sector**. It is convex and
nonempty. For nonemptiness use
[finite Helly, Corollary 2.21](https://arxiv.org/pdf/2308.13010v2#page=11).
Our proof adds one side at a time. Project a vertex in the old intersection
to its [gate](Gates.md) in the new side. For each old side, pick a point
where it meets the new one. The gate is on a shortest path to that point,
so it stays in every old side.

Given a finite cut, choose one label excluding each deleted vertex.
The resulting sector avoids the cut and lies in a single component
because it contains shortest paths between its vertices. Any two sectors
meet by taking both lists together. Thus the components agree for nested
cuts, and the choice of lists makes no difference.

## Why the hypotheses differ

* **Distinguishing choices.** Remove a finite set meeting all edges
  changing a given label. The label is constant on each remaining
  component. The selected component meets the chosen side, so the end
  determines this answer. Repeat for each label. This direction works
  even at vertices of infinite degree.
* **Reaching an end.** Pick a vertex in the component specified by the
  end for each cut. Take one ultrafilter on cuts containing all tails
  under inclusion. For each label take the answer selected by that
  ultrafilter. Every finite list holds together along the ultrafilter.
  With finite degrees, the labels on edges incident to any vertex
  distinguish it from every other vertex. A shortest path leaving it
  changes one of those labels. The limit therefore cannot be a vertex,
  since our family escapes every finite cut. Its sectors meet the
  specified components, so it gives the required end.
* **Losing a distinction.** Suppose one label has a crossing edge
  outside every finite cut. Pick such an edge for each cut. With finite
  degrees both endpoint families give boundary choices. Use the very
  same ultrafilter for both. They disagree on that one label and agree
  on all others. Beyond any fixed cut the endpoints are adjacent in
  its complement, so the two choices give the same end.

These are statements about sets. We do not construct a topology or
prove the compactification theorem in Lean.

## Lean results

* [WallChoice](../GGT/Ends/WallChoice.lean) proves
  `IsMedianGraph.finite_helly` and constructs `WallDual.Boundary.toEnd`.
  The sector condition `TendsTo` characterises the end.
* [WallEnd](../GGT/Ends/WallEnd.lean) gives `toEnd_injective`,
  `toEnd_surjective`, `same_end_of_escaping_edges` and `toEnd_bijective_iff`.
* For a [tree](Trees.md), one endpoint of each labelled edge suffices.
  [IsTree.toEnd_bijective](../GGT/Tree/WallEnds.lean) applies to every
  locally finite tree with its rooted edge coordinates.
* [LineWallEnds](../GGT/Examples/LineWallEnds.lean) and the
  [proof tests](../GGTTest/Ends/WallEnd.lean) check that both thresholds
  and rooted edges give exactly two boundary choices on the integer line,
  and that the two constant threshold choices yield distinct ends.
  These are proofs. The ultrafilter construction is noncomputable.
