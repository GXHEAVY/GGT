# When do two projections suffice?

**Sources.** [Behrstock, Hagen and Sisto, proof of Lemma 2.6, pp. 1745–1746](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=15)
identify the hyperplanes crossing an image of a convex subcomplex in a
CAT(0) cube complex. [Knauer and Marc, Lemma 4.6, author version p. 18](https://www.ub.edu/comb/koljaknauer/topegraphs_rev2dcg.pdf#page=18)
describe gates to convex subgraphs of partial cubes by sign composition.
We use the common coordinate argument to apply the two steps in
[Dress and Scharlau, proof of Theorem (c), p. 117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=126)
to inputs anywhere in a graph with exact wall coordinates.

Let a connected simple graph have [exact wall coordinates](Walls.md).
Take any vertex sets $A,B$. Let $I$ be the set of gates in $A$ of
vertices in $B$. Suppose $x$ has a gate $b$ in $B$ and $b$ has a
gate $a$ in $A$. Then **$a$ is the gate of $x$ in $I$**.

Only these two gates need to exist. If both projections are defined
everywhere we obtain $p_I=p_A\circ p_B$ on the whole graph.
In a general connected graph, [three projections](GateImage.md)
suffice for gated sets. What saves the first one here?

## Look at one label

A label **cuts** a set when both values occur there. The
[gate rule](GateWalls.md) says that a gate keeps the input value if
some point in the target has that value. In particular, a label
cutting the target is preserved.

Suppose a label cuts $I$. It cuts $A$ since $I$ lies in $A$.
The two different values in $I$ must therefore have come from
different values in $B$. So the label cuts both $A$ and $B$.
Conversely, suppose the label cuts both and every point of $B$
has a gate in $A$. Project two witnesses in $B$. They retain
their different values and witness the cut in $I$.

For the two-step result we only use the forward implication.
Pick $z$ in $I$. Every label separating $a$ from $z$ cuts $I$,
so both projections preserve it. Thus no such label separates
$x$ from $a$. This is exactly the criterion for $a$ to lie on
a shortest route from $x$ to $z$.

## Two tests

- In the integer grid take the upper and lower edges of the unit
  square with lower left corner at the origin. From $(2,2)$ project
  onto the upper edge, reaching $(1,1)$, then onto the lower edge,
  reaching $(1,0)$. This is the gate to the projected set. The rule
  concerns the final vertex. Starting at $(1,0)$ would give a
  round trip through $(1,1)$.
- On the two disjoint edges in the [five-vertex example](GateImage.md)
  those two projections can give the wrong answer. Consequently
  $K_{2,3}$ admits no exact wall map. Every [median graph](Medians.md)
  has such a map by [recovering the edge sides](MedianTest.md), so
  this graph also fails the median condition.

## Lean declarations

- [GateImageWalls](../GGT/Metric/GateImageWalls.lean) proves
  `IsGate.agree_of_cut`, `IsWallMap.cuts_of_gateImage`,
  `IsWallMap.cuts_gateImage_iff`, `IsWallMap.gateImage_two_steps`
  and `IsMedianGraph.gateImage_two_steps`.
- [GateOrder](../GGT/Examples/GateOrder.lean) proves `no_wallMap`.
  The [tests](../GGTTest/Metric/GateImageWalls.lean) check the grid
  calculation from $(2,2)$, the obstruction, the median consequence
  and equality of the cutting labels of the two images for gated sets.
