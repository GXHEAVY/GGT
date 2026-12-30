# How does a honeycomb fill a cubic grid?

**Sources.** [Graf and Porta, §3.1, Figure 2 and (7)](https://arxiv.org/pdf/1207.5989#page=6)
give the neighbours of a honeycomb site. [Eppstein, §2, Figure 1 and pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2)
places this graph in two layers of the integer grid and gives the
distance formula for generalised diamond graphs.
[Nica, Figure 3 and Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12)
identifies the honeycomb's dual with the cubic grid. We connect the
periodic cell description to both results and prove the dual comparison
for every finite number of coordinates from three onwards.

## Three neighbours, three coordinates

A cell of the [periodic net](PeriodicNets.md) has sites $A$ and $B$.
Use the following integer coordinates.

$$
A(i,j)=(-i,-j,i+j),\qquad B(i,j)=(-i,-j,i+j+1).
$$

The sum is zero on $A$ and one on $B$. Conversely the first two
coordinates recover the address and the sum identifies the site.
Translation by $(a,b)$ adds $(-a,-b,a+b)$, preserving the sum.
The three neighbours of $A(i,j)$ have a simple description.

| Neighbour | Coordinate increased by one |
| --- | --- |
| $B(i-1,j)$ | first |
| $B(i,j-1)$ | second |
| $B(i,j)$ | third |

The signs reflect our choice of cell addresses. The graph includes
only the undirected nearest-neighbour steps. We use no hopping weights.

## Why there are no detours

In any finite number of coordinates keep all integer vectors whose
coordinate sum is zero or one. Connect two of them when exactly one
coordinate changes by a unit. The graph distance is

$$
d(x,y)=\sum_i |x_i-y_i|.
$$

An edge can reduce the sum of absolute differences by at most one.
Suppose $x$ and $y$ differ. If the sum of $x$ is zero, some coordinate
of $x$ is smaller than the corresponding coordinate of $y$. Otherwise
all would be at least as large and one strictly larger, contradicting
the allowed sums. Increase that coordinate by one. At a sum of one,
the reverse argument supplies a coordinate to decrease. Either move
stays in the layers and reduces the remaining distance by one.

These steps also give [exact wall coordinates](Walls.md). The label
$(i,k)$ asks whether $k<x_i$. Moving by one changes exactly one
answer. If the move takes us closer to $y$, this is an answer on
which the starting point disagrees with $y$. Compare
[Eppstein, proof of Theorem 1](https://arxiv.org/pdf/0807.2218#page=4).

## Why the dual fills the grid

The [dual](WallDual.md) requires a choice at every label, pairwise
consistency and only finitely many changes from a base vertex.
Pairwise consistency can detect the loss of a pattern on two labels.
It cannot detect a restriction that preserves **every** such pattern.

Take a point of the full grid and any two labels. They inspect at most
two coordinates. Choose a third coordinate that neither inspects and
adjust it to bring the sum to zero. The resulting point lies in the
layers and gives the original two answers. Conversely every point of
the layers is already a grid point. Thus the choices consistent for the
layers are exactly those consistent for the grid. Use the same base
vertex, so the finite-change condition and the one-wall edges agree too.

The full grid is [median](Medians.md) by taking the middle of the three
values in each coordinate. Its own finite-change dual therefore
[recovers the grid](GateWalls.md). Under this identification each
original site maps to its displayed coordinates. With just two
coordinates the argument fails. Both entries can be positive in the
full grid, but their sum would be at least two in the layers.

## One hexagon

Consider the three $A$ sites at addresses $(0,0),(-1,0),(0,-1)$.
Their coordinatewise median is $(0,0,-1)$. The three intervening $B$
sites at $(-1,0),(0,-1),(-1,-1)$ give $(1,1,0)$. The sums are $-1$
and $2$, outside the allowed layers. These are the two missing corners
of the [six-cycle](WallDual.md), now located in the cubic grid.
Compare the [same corners after changing labels](DualRelabel.md).
They are three steps apart. In particular the original honeycomb is
not a median graph.

## Lean results

* [AxisSteps](../GGT/Metric/AxisSteps.lean) proves connectedness, distance
  and the threshold wall property from the unit step and progress tests.
  [IntegerGrid](../GGT/Metric/IntegerGrid.lean) applies these tests to
  the grid and its two layers.
* [DualRestriction](../GGT/Metric/DualRestriction.lean) proves
  `realizesPairs_iff` and transports dual vertices and edges.
  [DiamondDual](../GGT/Metric/DiamondDual.lean) gives `IntegerGrid.dualIso`,
  its value on vertices and the two-coordinate obstruction.
* [HoneycombDual](../GGT/Crystallography/HoneycombDual.lean) gives
  `Honeycomb.layerIso`, `coords_translate`, `dist` and `dualIso_principal`.
  [HoneycombCorners](../GGT/Examples/HoneycombCorners.lean) proves the
  two majority identities and `Honeycomb.not_median`.
* The [tests](../GGTTest/Crystallography/HoneycombDual.lean) evaluate the
  coordinate formula from $A(0,0)$ to $B(-1,-1)$ and $A(1,1)$, obtaining
  3 and 4. Separate proofs give the graph distances and check the missing
  corners' distance in the dual. The graph isomorphism is noncomputable.
