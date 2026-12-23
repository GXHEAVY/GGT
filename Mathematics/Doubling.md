# From expansion to nonamenability

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Definition 30 and Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19)
connect Gromov's doubling condition with matchings. We prove the matching
equivalence at a specified integer radius in connected locally finite
graphs. Here doubling refers to **enlarging a finite set**. It is distinct
from the covering condition for doubling metric spaces.

## Two copies of the vertex set

Suppose every finite vertex set satisfies $|S|\leq k|\partial S|$ with
$k$ a positive integer. Add the outside neighbours and repeat. Each
step adds at least $|S|/k$ vertices, since the current set contains the
original set. After $k$ steps the closed neighbourhood has size at least
$2|S|$. We say the graph doubles at radius $k$.

Give each of two copies of each vertex the same possible destinations,
namely its radius-$k$ ball. Any finite collection of requests lies over
a finite set $S$ of vertices. There are at most $2|S|$ requests and at
least $2|S|$ destinations available between them. Each request has finitely
many choices by local finiteness. Hall's theorem gives an injection
$$f:\{0,1\}\times V\longrightarrow V,\qquad d(x,f(i,x))\le k.$$

The reverse injection $x\mapsto (0,x)$ moves no vertex. The relational
Schröder–Bernstein theorem therefore gives a bijection with the same bound.
Conversely, the images of both copies of $S$ witness doubling. The
[Lean proof](../GGT/Metric/Doubling.lean) proves existence. It provides no
algorithm to compute the matching.

## Why the group cannot be amenable

[Observation 9](https://people.tamu.edu/~grigorch/publications/zCGH.pdf)
identifies bounded moves with piecewise translations for finitely generated
groups. In a connected Schreier graph for a finite generating family,
every move of distance at most $k$ uses an element of the finite word ball
of radius $k$. Partition the source by the chosen elements, assigning each
point to one piece. For an injection the images of the pieces are disjoint,
so finite additivity and invariance give the same mass to the image as to
the source. The two copies would give disjoint images each of mass one.

See the [piecewise translation lemma](../GGT/Amenability/Piecewise.lean)
and [Schreier graph application](../GGT/Amenability/Doubling.lean).
For a Cayley graph the edges use right multiplication. Inversion turns
these steps into the left action used for the probability.

## Ends and amenability

The [expansion theorem](EndExpansion.md) now proves nonamenability for
every finitely generated group with infinitely many ends. In contrast,
a [two-ended group](TwoEnds.md) has a cyclic subgroup of finite index
and hence polynomial growth. Combining this with the [trichotomy](Ends.md#how-many-ends-can-there-be)
gives the [criterion](../GGT/Amenability/Ends.lean) for finitely generated
groups with **more than one end**.

- Amenability is equivalent to having two ends.
- Nonamenability is equivalent to having uncountably many ends.

The [examples](../GGTTest/Amenability/Doubling.lean) give displacement
at most one in the standard free basis of rank at least two. They also
check why we need the hypothesis on ends. The product $F_2\times\mathbb Z$
has one end by the product theorem but contains a nonabelian free subgroup.

## The geometric criterion

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Observation 9 and Theorems 32 and 51](https://arxiv.org/pdf/1603.04212)
relate translations, doubling and the isoperimetric constant. For a group
acting transitively on a nonempty set, choose any finite generating family.
The following are equivalent.

- The action admits no invariant finitely additive probability.
- Its simple Schreier graph doubles at some integer radius.
- The graph has positive external vertex expansion.

The [Tarski alternative](Foelner.md) gives two copies matched by a finite
set of moves. The maximum word length of the moves bounds displacement.
This proves doubling. To [recover expansion](../GGT/Metric/VertexExpansion.lean),
suppose $S$ doubles at radius $r$. At least $|S|$ of the destinations
lie outside $S$. A shortest path to any such destination from $S$ reaches
the external boundary with fewer than $r$ steps remaining. If each
open radius-$r$ ball contains at most $M$ points, then
$$|S|\leq M|\partial S|.$$
The number of points in a ball is bounded by the corresponding word ball,
regardless of stabilisers. The matching argument above closes the cycle.

Use [`Group.Generators.not_amenable_iff_schreier_expansion`](../GGT/Amenability/Geometric.lean)
for a transitive action and `not_amenable_iff_cayley_expansion` for a
group. The [Baumslag–Solitar examples](../GGTTest/Amenability/Geometric.lean)
compare $BS(1,2)$ and $BS(2,3)$. Both have one end. Only the second has
positive vertex expansion. In particular, exponential growth in the first
group does not imply doubling of **all** finite sets at one fixed radius.

## Quasi-isometry invariance

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, revised Proposition 38 and footnote 4](https://arxiv.org/pdf/1603.04212#page=22)
require a uniform bound on the number of points in balls of each fixed
radius. In word metrics all balls of the same radius are translates, so
finite generating families give this automatically. A quasi-isometry
between such groups [preserves amenability](../GGT/Amenability/QuasiIsometry.lean),
even when it has no algebraic structure. Thus
[BS(1,2) and BS(2,3) cannot be quasi-isometric](../GGTTest/Amenability/QuasiIsometry.lean).
Both have one end.

Here is the [counting argument](../GGT/Metric/QuasiIsometryDoubling.lean).
Let $f:X\to Y$ be a quasi-isometry with coarse inverse $u$.
Each fibre of $f$ has bounded diameter, so its size is uniformly bounded
by some $M$. Likewise let $N$ bound the fibres of $u$. If $Y$ satisfies
the doubling condition, take a finite $S\subseteq X$ and iterate doubling
on $f(S)$ until its size has increased by a factor of at least $2MN$.
Taking the image under $u$ now yields at least $2|S|$ points. They lie
within bounded distance of $S$, since the number of iterations is
independent of $S$ and $u(f(x))$ stays uniformly close to $x$.
Exchanging the two maps proves the converse. For connected graphs with
the same ball bounds this also transfers positive vertex expansion.

### Why the correction matters

The [earlier statement](https://people.tamu.edu/~grigorch/publications/zCGH.pdf)
allowed balls that are finite with no uniform bound. Consider
[binary words](../GGT/Examples/LayeredRay.lean), with distance zero for
equal words and otherwise one plus the absolute difference of their lengths.
Each ball contains only words of bounded length. Yet a unit ball contains
the entire layer of words of its centre's length, which can be arbitrarily large.

Prepending either bit embeds two disjoint copies within distance two.
The length map onto $\mathbb N$ is a quasi-isometry with additive error one.
For every integer $r\geq 0$ the $r$-neighbourhood of $\{0,\ldots,r\}$ on
the ray has just $2r+1$ points, one short of doubling. So even an onto
quasi-isometry with finite fibres need not preserve this condition.
