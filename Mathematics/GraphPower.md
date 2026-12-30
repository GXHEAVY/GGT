# Can a full graph power create a geodesic direction?

**Source.** [Seward, proof of Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
uses graph powers for [Hamiltonian paths](DoubleRays.md). We ask
instead about a geodesic ray reaching a given [ball direction](BallEnd.md).

**No.** Take a connected graph $D$ and an integer $R\ge 1$. Join
all distinct vertices at distance at most $R$ to form the power $P$.
Fix a basepoint $o$ for both graphs and match directions under the
identity. A direction in $D$ contains a geodesic ray from $o$ exactly
when its counterpart in $P$ does. No local finiteness is needed.

In contrast, [adding selected edges](Shortcuts.md) can create
geodesic visibility. In the [interval chain](CliqueSpeed.md)
one can make the chosen direction visible using some bounded-length
edges. Including **every** edge up to the same bound loses visibility.

## An integer shortfall

For all vertices $x,y$ and all natural numbers $n$ we have

$$
d_P(x,y)\le n\quad\Longleftrightarrow\quad d_D(x,y)\le Rn.
$$

Replace each new edge by a walk of length at most $R$ or divide
an old shortest path into pieces of length at most $R$.
Thus sampling an old geodesic ray at multiples of $R$ yields a new
one. The tail still belongs to every prescribed component, by the
correspondence of directions.

Conversely let $r$ be a geodesic ray in $P$ starting at $o$ in the
matched direction. The reverse identity carries its tail into each
selected component in $D$ by `MapsBallEnd.reverse_between`. Define
$\delta_i=Ri-d_D(o,r(i))$. These integers lie in $[0,R-1]$ by the
distance comparison. They are nondecreasing since each step covers
at most $R$ old edges. Hence they are constant from some index on.
For sufficiently late $i\le j$ the old distance to $o$ therefore
increases by $R(j-i)$. This is also an upper bound on the distance
from $r(i)$ to $r(j)$, so $r(i)$ lies on a shortest path from $o$
to $r(j)$ in $D$.

## Recovering a ray in the chosen direction

The following argument also works for a sequence reaching a
direction in $D$ if each sufficiently late term lies between $o$
and every sufficiently late subsequent term. The second threshold
can depend on the first term.

Start at $o$ and keep the current vertex on shortest paths from $o$
to every sufficiently late term. Choose such a term farther from
$o$ than the current vertex and lying between $o$ and all sufficiently
late terms. Step towards it along a shortest path. The new vertex is
one step farther from $o$ and still satisfies the condition.
Iteration gives a geodesic ray.

Once past radius $m$, continue from the current vertex on a shortest
path from $o$ to a sufficiently late term in the selected component.
Distance from $o$ only increases on that continuation. Thus the
current vertex is already in that component. This proves visibility
in the original direction.

[GraphPower](../GGT/Ends/GraphPower.lean) proves
`SimpleGraph.Connected.stepGraph_dist_le_iff`,
`BallEnd.visible_of_intervals` and `MapsBallEnd.visible_stepGraph_iff`.
The [tests](../GGTTest/Ends/RayTests.lean) apply the last theorem
to all positive powers of the interval chain.
