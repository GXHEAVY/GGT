# How many sites lie exactly five edges away?

[Inoue and Nakamura, Definition 2.2](https://alco.centre-mersenne.org/item/10.5802/alco.367.pdf)
describe a periodic graph by a free lattice action with finite quotient.
[Graf and Porta, §3.1, Figure 2 and equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
give the nearest neighbours in the honeycomb. Here we count vertices in an
unweighted undirected graph. We use the adjacency data from their equation
and discard the hopping parameter.

## Keep the cell address

Use two sites $A,B$ and a cell address $(i,j)$ in $\mathbb Z^2$.
From $A(i,j)$ one can move to

$$
B(i,j),\quad B(i-1,j),\quad B(i,j-1).
$$

Reverse the edges to get the moves from $B$. The first shell about $A(0,0)$
has three distinct vertices, all with label $B$. Keeping just the label would
merge them. Following translations of the starting site would miss all three,
since a translation preserves the label. [Honeycomb.missed_neighbor](../GGT/Crystallography/Honeycomb.lean)
proves the obstruction already at distance one.

## Count the shells

The following example prints the counts for radii zero through five.

```lean
import GGT.Crystallography.Honeycomb

open Honeycomb

#eval (List.range 6).map fun n ↦ (net.shell origin n).card
```

The counts are $1,3,6,9,12,15$. These [finite checks](../GGTTest/Crystallography/Honeycomb.lean)
include the centre. [Nakamura et al., Example 3.2](https://journals.iucr.org/a/issues/2021/02/00/pl5008/index.html)
give the general formula. A [separate count](HoneycombShell.md) proves
it from either site type for every radius.

## Why is the count exact?

The [input table](../GGT/Crystallography/PeriodicNet.lean) lists pairs
of destination site and displacement for each site in a finite cell.
Every entry has a reverse with negated displacement. The full graph
removes loops and identifies repeated edges. Its definition permits any
additive commutative group of addresses, including integer lattices.

Start with a singleton. At each step take the union of the current ball
and the neighbours of every point in it. After $n$ steps a vertex is in
the ball exactly when there is a walk of length at most $n$ to the centre.
Indeed, deleting the last edge of a nonempty walk gives a walk one step
shorter. Conversely, appending an edge increases length by one.

[SimpleGraph.mem_bfsLayer](../GGT/Graph/BreadthFirst.lean) proves that
subtracting the preceding ball selects exactly the vertices at distance
$n$, with a separate case for zero. Finite sets remove duplicate visits.
Different layers are disjoint. We use extended distance, so unreachable
vertices have infinite distance and never appear.

Each requested radius takes finitely many expansions. The procedure may
revisit earlier vertices and makes no claim about the cost of computing a
large radius. Its conclusion concerns the supplied table. To use it for a
specific material one must still justify the choice of sites and edges.
The [growth theorem for periodic graphs](PeriodicGraphs.md) addresses the
separate question of growth type.
