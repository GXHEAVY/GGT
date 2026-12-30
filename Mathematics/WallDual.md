# Which vertices complete the six-cycle?

**Sources.** [Nica, §4, pp. 303–305](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7)
constructs the graph of almost principal ultrafilters. [Bandelt, Chepoi
and Eppstein, p. 6](https://arxiv.org/pdf/1005.1721#page=6) explain why
two alternating triples in an isometric six-cycle force a cube in a
median graph.

Try to meet halfway between each pair of alternate vertices on a
six-cycle. [One triple has no median](Medians.md#a-missing-meeting-point).
Can we add vertices to solve the problem while keeping all six original
vertices at exactly their old distances?

## Choosing sides

Take a connected simple graph and an [exact wall map](Walls.md#a-test-on-edges)
$W$. Each label gives two complementary sides according to whether the
label belongs to $W(x)$. Both are [convex](Gates.md). A shortest route
between two vertices on one side cannot cross the wall and return.
This is the [halfspace](../GGT/Metric/Halfspace.lean) condition of
[Cashen, Definition 1.3.37](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191),
allowing trivial sides here.

Pick a base vertex $o$. A [dual vertex](../GGT/Metric/WallDual.lean)
chooses one side of each wall, subject to two rules.

1. Every two chosen sides intersect, including a side paired with itself.
2. Only finitely many choices differ from those at $o$.

The first rule expresses upward closure. Choosing a side and rejecting
a larger one would give disjoint choices. Conversely, disjointness means
one chosen side lies in the complement of the other. The second rule
keeps us in the component of the original vertices. Each $x$ gives its
**principal** choices $W(x)$. There is no requirement that *all* chosen
sides share a vertex.

## Counting steps

Join two dual vertices when one choice changes. A path must change
every differing bit. To attain this lower bound, choose an
inclusion-minimal current side among the finitely many disagreements
with the destination. Flip that choice. If some other retained side
missed the new side, it would lie inside the old side and would itself
have to change. This contradicts minimality. Equality of those sides
is impossible for different labels, since an original edge crossing a
nonconstant cut changes just one label.

Thus [distance](../GGT/Metric/DualDistance.lean) counts differing walls.
Nica counts both halfspaces of a changed wall and divides by two.
Our single bit already counts the wall once. In particular the principal
map preserves all original distances.

For any three vertices take the majority choice on each wall. Each
pair of winning choices occurs together in one of the three vertices,
so its sides intersect. Only finitely many choices can differ from the
base vertex. The [majority criterion](Medians.md#what-can-the-walls-tell-us)
now gives a median graph.

## The eight corners

In cyclic order the six codes are
`000, 100, 110, 111, 011, 001`. Each pair of coordinates exhibits
all four possible bit pairs when the coordinates are distinct. A repeated
coordinate permits 00 and 11. Thus every three-bit code gives a
consistent choice. The [cube equivalence](../GGT/Examples/DualCube.lean)
identifies its edges by single-bit changes. The even triple adds `010`
and the odd triple adds `101`. These opposite corners are three steps apart.

```lean
import GGT.Examples.DualCube

open SimpleGraph MedianCycle

example (i j : Fin 6) :
    (WallDual.graph walls 0).dist (cube (walls i)) (cube (walls j)) = (cycleGraph 6).dist i j :=
  WallDual.dist_principal isWallMap connected 0 i j
```

The [tests](../GGTTest/Metric/WallDual.lean) check both triples and the
opposite corners. All distances here count edges. Constructing filled
cubes and proving CAT(0) comparison for their intrinsic metric would
require further work.
