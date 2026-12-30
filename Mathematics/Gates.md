# Which shortest routes pass through a projection?

**Sources.** [Cashen, Definition 1.3.20 to Proposition 1.3.23, pp. 185–186](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185)
gives gates, projections in median graphs and the square example.
[Proposition 20 on convex sets in Cartesian products](https://www.mdpi.com/2227-7390/8/11/1927)
motivates the product calculation.

Take a connected simple graph with unit edges. Write $[u,v]$ for the
vertices on shortest routes from $u$ to $v$. A vertex set $S$ is **convex**
if it contains $[u,v]$ whenever it contains its endpoints. A **gate** of
$x$ in $S$ is a vertex $a$ of $S$ with

$$
d(x,a)+d(a,b)=d(x,b) \qquad (b\in S).
$$

Thus for each destination $b$ in the set, **some** shortest route from
$x$ to $b$ goes through $a$. Consider the horizontal axis in the integer
grid. From $(0,1)$ the gate is $(0,0)$. To reach $(1,0)$ we can also go
through $(1,1)$ in two steps, missing the gate.

## Finding the gate

Suppose the graph is [median](Medians.md) and $S$ is nonempty and convex.
Pick a nearest point $a$ to $x$. This works even for infinite sets because
the distances are natural numbers. Given $b$ in $S$, the median of
$x,a,b$ belongs to $[a,b]$, hence to $S$. It also belongs to $[x,a]$.
Any point there other than $a$ would be closer to $x$. So the median
is $a$ and lies in $[x,b]$, giving the gate equation. The equation forces
any other nearest point to have distance zero from $a$.

Once gates exist, connectedness suffices for two more conclusions.

* If every vertex has a gate, $S$ is convex. For $x$ on a shortest route
  between two points of $S$, routing both halves through its gate would
  spend twice the distance from $x$ to the gate. The triangle inequality
  leaves no room for that cost.
* Projection never increases distance. For gates $a,b$ of $x,y$ in the
  same set, bound $d(x,b)$ via $y$ and $d(y,a)$ via $x$. Substitute the
  gate equations and add. Cancelling gives $2d(a,b)\le 2d(x,y)$.

See [gates and nearest points](../GGT/Metric/Gates.lean). Here is a use
of the distance estimate on the grid.

```lean
import GGT.Examples.GridProjection

open AxialGrid

example (p q : ℤ × ℤ) :
    graph.dist (horizontal p.1) (horizontal q.1) ≤ graph.dist p q :=
  (horizontal_gate p).dist_le (horizontal_gate q) isMedianGraph.connected
```

## Does an isometric image have to be convex?

In a Cartesian product of two connected graphs the intervals factor.
A pair of gates gives a [gate for the product set](../GGT/Metric/GateProduct.lean). Every
convex set is the product of its two convex projections, since each pair
of points forces both other corners of their rectangle into the set.

[Bandelt, Chepoi and Eppstein, Theorem 1, p. 9](https://arxiv.org/pdf/1005.1721#page=9)
study which graphs admit an isometric embedding into two trees.
Our [criterion](../GGT/Metric/ProductEmbedding.lean) checks a **given map**
from a connected graph into a Cartesian product of two connected graphs.
It preserves distances exactly when both conditions hold.

1. Every edge maps to a product edge.
2. For every step from $x$ to a neighbour $y$ closer to a target $z$,
   each coordinate of the image of $y$ lies between the corresponding
   coordinates of the images of $x$ and $z$.

Necessity follows by splitting a shortest route at the first step.
Conversely the second test lets us add that step to the remaining image
distance. Induction along a shortest walk gives the result.

In the product of two integer lines the map
$i\mapsto(\min(i,0),\max(i,0))$ passes both tests. Its image misses
$(-1,1)$ between $(-1,0)$ and $(0,1)$, so convexity fails.

Even for a convex line, [tree displacement](TreeAutomorphisms.md#why-the-axis-is-unique)
can fail. Translation one step east moves every grid point one step.
The tree formula with the horizontal axis would predict $1+2|j|$ at
height $j$. See the [two lines](../GGT/Examples/GridProjection.lean)
and [checked examples](../GGTTest/Metric/Gates.lean).
