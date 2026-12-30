# How do two gated sets face each other?

**Sources.** Dress and Scharlau, *Gated sets in metric spaces*,
[Proposition 2, p. 115](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=124)
and [Theorem (a), (c) and proof, pp. 116–117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=125),
give the projection argument. We specialise to connected simple graphs.
[Cashen, Definition 1.3.43 and Lemma 1.3.44, pp. 192–193](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=192)
define a halfspace boundary and prove convexity. We deduce it via gate images.

Let every vertex have a [gate](Gates.md) in each of two sets $A,B$.
Write $p_A,p_B$ for these projections. The part of $A$ seen from $B$ is
$I=p_A(B)$. In Lean, `gateImage` takes the target set first.
The set $I$ is itself gated. For any vertex $x$ its gate is

$$
p_I(x)=p_A(p_B(p_A(x))).
$$

For $x$ already in $A$ the first step does nothing. This is the domain
used in the proof of (c) on p. 117. Proposition 2 explains how to pass
from this relative projection to an ambient one. The distinction matters
when reading the two-map formula on p. 116.

## Why the route goes through the gate

Put $a=p_A(x)$, $b=p_B(a)$ and $z=p_A(b)$. To reach any $w$ in $I$, a
shortest route from $x$ can go through $a$. We need to show that a
shortest route from $a$ to $w$ can go through $z$.

Write $w=p_A(y)$ with $y$ in $B$ and put $v=p_B(w)$. Then $v$ lies on
a shortest route from $w$ to $y$, so its gate in $A$ is still $w$.
Now travel from $a$ to $v$ via $b$. This route can be shortest since
$b$ is the gate in $B$. The leg from $a$ to $b$ can go through $z$.
On the remaining shortest route from $z$ to $v$ we can pass through $w$,
since $z$ lies in $A$. The portion up to $w$ proves the claim.

## What happens if we skip the first step?

Our example is the complete bipartite graph $K_{2,3}$ with parts
$\{u_0,u_1\}$ and $\{v_0,v_1,x\}$. Take the disjoint edges
$A=\{u_0,v_0\}$ and $B=\{u_1,v_1\}$. Each vertex outside an edge
is adjacent to one endpoint and two steps from the other, so each edge
is gated. Both endpoints of $A$ occur as gates of vertices of $B$.

| Route from $x$ | Result |
| --- | --- |
| Directly to $I=A$ | $u_0$, one step away |
| Via $B$ and then $A$ | $u_1$ then $v_0$, two steps away |
| Via $A$, then $B$, then $A$ | $u_0$, then $v_1$, then $u_0$ |

Thus the two steps alone need not give an ambient gate. The example
does not affect the gatedness of the image.

## A wall in a median graph

The **inner boundary** of a set $H$ consists of its vertices adjacent
to some vertex outside. If $H$ is gated, this is exactly $p_H(H^c)$.
Across an edge entering $H$ the gate is the endpoint in $H$.
Conversely, the first step from a gate towards its outside input on
a shortest path must leave $H$, by minimality of the gate distance.

For a halfspace in a [median graph](Medians.md), both sides are
convex. A boundary vertex and its opposite neighbour witness that both
sides are nonempty, so both are gated. Their gate image is gated and
therefore convex. An empty boundary is convex as well, covering the
empty and full sides. This applies to sides of [wall coordinates](Walls.md)
when the graph is median. The [wall rule](GateWalls.md) then describes
which labels change on projection.

In the integer grid take $H$ given by $i\le 0$. Every $(n,j)$ with
$n>0$ projects to $(0,j)$. Opposite sides of a unit square along the
cut retain their two different heights, while all positive depths at
one height give the same boundary vertex.

## Lean declarations

- [Gate images](../GGT/Metric/GateImage.lean) gives `IsGate.return_gate`,
  `IsGate.gateImage`, `Connected.gateImage_gated`,
  `Connected.innerBoundary_eq_gateImage` and `IsHalfspace.innerBoundary_convex`.
- [The five vertices](../GGT/Examples/GateOrder.lean) checks `gated`,
  `image_eq` and `two_steps_fail` by reducing graph distances to a finite
  table and checking the cases in the kernel.
- [Tests](../GGTTest/Metric/GateImage.lean) apply both conclusions on the
  five vertices, prove the grid assertions with variable height and depth,
  and check the empty and full boundaries.
