# When do three vertices have a common meeting point?

**Sources.** [Cashen, Definition 1.3.1 and Exercises 1.3.2 and 1.3.5, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179)
gives the median condition and asks about trees and a bipartite obstruction.
[Gregor, Lecture 5, Proposition 7](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=4)
computes medians by majority in a finite cube. We apply that argument to
a graph with given wall coordinates, allowing infinitely many labels.

Imagine three travellers at vertices $x,y,z$ of a connected simple graph.
They want a meeting point $m$ through which **each pair** could travel
without a detour. For example, the first pair needs

$$
d(x,m)+d(m,y)=d(x,y).
$$

Use unit edge lengths and allow meetings only at vertices. Write $[x,y]$
for the vertices on at least one shortest walk from $x$ to $y$.
A **median** belongs to all three intervals $[x,y]$, $[y,z]$ and $[z,x]$.
Different pairs may use different walks. A
[median graph](../GGT/Metric/Median.lean) has exactly one such vertex
for every triple. If two starting points coincide, their interval forces
that point to be the median.

## Start with a tree and a grid

In a tree, project $z$ onto $[x,y]$. The [tree projection](Trees.md#where-three-paths-meet)
lies on both paths from $z$ to the endpoints, and it is unique. This gives
[`IsTree.isMedianGraph`](../GGT/Tree/Median.lean) without any degree bound.
In turn, medians give [projections onto nonempty convex sets](Gates.md).

In the integer grid with horizontal and vertical unit steps, take
$(0,0),(2,0),(1,3)$. The first two force the meeting onto the horizontal
segment between them. The other two pairs force its first coordinate
to be both at most and at least one. So the answer is $(1,0)$.

[Bottinelli and Kaiser, §3, p. 126](https://archive.intlpress.com/site/pub/files/_fulltext/journals/hha/2021/0023/0002/HHA-2021-0023-0002-a007.pdf#page=6)
explain why this works for Cartesian products. A step changes just one
factor, so the distances add. A detour in either coordinate gives
a detour in the product. Conversely, equality in both coordinates gives
equality in the product. Thus the interval factors, and the two coordinate
medians give the unique [product median](../GGT/Metric/MedianProduct.lean).

The [axial grid](../GGT/Examples/MedianGrid.lean) is the product of two
integer lines. It also has [arbitrarily long closed walks](LocalGeodesics.md#why-hyperbolicity-matters)
whose short segments are all shortest, for any prescribed finite window.
Having unique medians cannot by itself force long-range progress.

## What can the walls tell us?

Suppose a [wall map](Walls.md#a-test-on-edges) records the labels $W(x)$
whose chosen side contains $x$. For any two vertices the labels on which
they differ form a finite set of size equal to their distance.
Each individual $W(x)$ may be infinite.

If two travellers start on the same side of a wall, their meeting point
must be on that side too. Otherwise their route through the meeting point
crosses that wall twice. For every label at least two travellers agree.
Hence the only possible answer has coordinates

$$
W(m)=(W(x)\cap W(y))\cup(W(y)\cap W(z))\cup(W(z)\cap W(x)).
$$

Conversely, if a vertex has these coordinates, no pair can cross the same
wall on both legs. The [interval test](../GGT/Metric/Walls.lean) places
that vertex in all three intervals. Since equal wall sets imply distance
zero, two answers must coincide.

Thus [`IsWallMap.isMedianGraph_iff`](../GGT/Metric/WallMedian.lean)
characterises median graphs **given a wall map**. The image must contain the
majority for every triple. Constructing walls from the median property is
a separate problem.

## A missing meeting point

The [dual graph](WallDual.md) restores both missing corners of this example.

Label the vertices of a six-cycle in this order, joining the last back to
the first. Each bit indicates which side of one wall contains the vertex.

```text
        000 ─── 100
       ╱           ╲
     001           110
       ╲           ╱
        011 ─── 111
```

The [six-cycle proof](../GGT/Examples/MedianCycle.lean) checks that the
number of differing bits gives the exact distance for all 36 ordered
pairs. It uses [breadth-first layers](../GGT/Graph/BreadthFirst.lean)
with neighbours one step in either direction modulo six.

Take alternate vertices $000,110,011$. Their majority is $010$, missing
from the cycle. These three vertices have no median even though the wall
count recovers every distance. Compare [Gregor, Lecture 5, Figure 5](https://ktiml.mff.cuni.cz/~gregor/hypercube/hypercubes_lec5.pdf#page=5)
for the distinction between isometric subgraphs of cubes and median graphs.

```lean
import GGT.Examples.MedianCycle
import GGT.Examples.MedianGrid

example : AxialGrid.graph.IsMedianGraph := AxialGrid.isMedianGraph

example : ¬ ∃ m, (SimpleGraph.cycleGraph 6).IsMedianVertex 0 2 4 m :=
  MedianCycle.no_median
```

The [importing tests](../GGTTest/Metric/Median.lean) also check the specific
grid triple, the repeated endpoint on the cycle, and majority closure for
the wall map obtained from tree edges.
