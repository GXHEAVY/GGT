# When do quasi-geodesic rays have geodesic representatives?

**Sources.** Gouëzel, [§11, pp. 73–74](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=73),
gives the finite Morse lemma. [Abbott and Manning, Theorem 2.5](https://arxiv.org/pdf/2105.02333#page=5),
compare existing quasi-geodesics with matching endpoints. In finite-dimensional
CAT(0) cube complexes, [Beyrer and Fioravanti, Proposition 2.8](https://arxiv.org/pdf/1810.08087#page=16),
find a combinatorial ray close to a CAT(0) ray from the same vertex.
Here we construct a geodesic directly in a graph.

## The hypotheses

Take a connected [modular graph with finite intervals](ProductRay.md)
and [uniformly thin triangles](Hyperbolicity.md). Each triple has
at least one median. Vertex degrees can be infinite. In particular,
any [median graph](Medians.md) with uniformly thin triangles qualifies.

Let $r(0),r(1),\ldots$ have a common natural number $A$ such that

$$
d(r(i),r(i+1))\le A,\qquad i\le j+A(d(r(i),r(j))+1)
$$

for all indices. These are the [finite Morse](Morse.md) hypotheses
on every prefix. For a quasi-isometric embedding with common integer
constant $C$, put $d=d(r(i),r(j))$. The two bounds
$d\le C|i-j|+C$ and $|i-j|\le Cd+C$ give $A=2C$.
No adjacency or injectivity is needed.

## A uniform bound in both directions

Fix $A$ and $L$. In this graph there is a bound $B$ for all such
sequences and all basepoints $o$ within $L$ of $r(0)$. There is a
unit-speed geodesic ray $s$ from $o$ with

* every $s(k)$ within $B$ of some $r(i)$, and
* every $r(i)$ within $2B$ of $s(d(o,r(i)))$.

The Hausdorff distance between the images is thus at most $2B$.
The second estimate uses the radius as a parameter. On the integer
line take $r(i)=2i$ and $s(k)=k$. Their images have Hausdorff
distance one, but the distance at equal indices is $i$. If the
geodesic must start at $-L$, the distance from its first vertex to
the sample set is at least $L$.

## Finding a ray

First consider a sequence starting at $o$. Apply the finite Morse
lemma to each prefix with the same bound $M$. For $i\le j$, the
vertex $r(i)$ is within $M$ of a shortest path from $o$ to $r(j)$.
It follows that $(r(i)|r(j))_o\ge d(o,r(i))-M$. Indeed, going
from $o$ to $r(j)$ via $r(i)$ costs at most $2M$ extra. The time
inequality forces $d(o,r(i))$ to tend to infinity. Moving the
basepoint a bounded distance changes the products by at most that
distance. Thus the sequence passes the [Gromov test](ProductRay.md).

To construct the ray from an arbitrary prescribed $o$, replace just
$r(0)$ by $o$. This moves each term by at most $L$. The new
sequence satisfies the same type of bounds with constant
$A+2AL+2L$. Apply the preceding argument and use the finite-interval
construction on the modified sequence. It gives a ray $s$ such that
each $s(k)$ lies on shortest paths to **arbitrarily late** modified
terms. The endpoints may depend on $k$.

Use the finite Morse bound $M$ for the modified constant and put
$B=M+L$. Any such shortest path stays within $B$ of the original
samples. In particular this holds for $s(k)$. Conversely fix $i$
and set $k=d(o,r(i))$. Choose an endpoint of index at least $i$
with a shortest path through $s(k)$. On this path there is a vertex
$z$ within $B$ of $r(i)$. Its radius differs from $k$ by at most
$B$. Since it and $s(k)$ lie on one shortest path, their distance
equals this difference in radii. The triangle inequality gives the
claimed $2B$ estimate.

## Consequences for directions

A [ball direction](BallEnd.md) in this class admits a
[quasi-isometric ray](Shortcuts.md) exactly when it is
[geodesically visible](Visible.md). For this equivalence the product
test already suffices. It does not imply that every direction has
such a ray. Among median graphs with thin triangles, a
quasi-isometry preserves and reflects geodesic visibility because
it preserves and reflects the quasi-isometric ray condition.

The [interval chain](CliqueSpeed.md) distinguishes the two
conditions, so it fails every uniform thin-triangle bound.
The [line times an infinite star](StarBall.md) has unbounded
vertex degrees. Its projection to the line is a quasi-isometry, so
it inherits thin triangles. Each of its two ball directions is
visible even though both give the same finite-cut end.

## Lean results

* [MorseRay](../GGT/Ends/MorseRay.lean) proves
  `SimpleGraph.Connected.gromovSequence_of_prefixes`,
  `BallEnd.visible_iff_quasiVisible` and
  `MapsBallEnd.visible_iff_of_quasiIsometry`.
* [InfiniteMorse](../GGT/Ends/InfiniteMorse.lean) proves
  `IsQuasiGeodesic.of_close`, `Connected.radial_bound` and
  `Connected.infinite_morse`. The last statement gives the explicit
  pointwise inequalities. The [tests](../GGTTest/Ends/ProductTest.lean)
  apply them to the doubled sequence and verify its same-index
  distance, the interval-chain obstruction and star-product visibility.
