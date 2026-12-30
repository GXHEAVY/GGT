# When does projection preserve a Gromov class?

**Sources.** Cashen, [Definition 1.3.20, p. 185](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185),
gives the gate condition. Dey and Kapovich,
[Corollary 2.7, p. 11](https://arxiv.org/pdf/2301.02354v3#page=11),
characterise accumulation in the limit set of a quasiconvex subset
of a hyperbolic group by unbounded nearest projections. They allow
arbitrary sequences. We start with a Gromov sequence in a graph
that may have infinite degrees. Compare Gouëzel,
[§10, p. 66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=66),
for an approximate distance identity at a nearest point of a
quasiconvex set in a geodesic hyperbolic space. We use exact gates
in connected graphs.

## The alternatives

Let $p$ be a [gate projection](Gates.md) onto $S$. For each vertex
$x$ and each $y\in S$ the equality
$d(x,y)=d(x,p(x))+d(p(x),y)$ holds. Let $r$ be a
[Gromov sequence](ProductRay.md) based at any vertex $o$.
If triangles are [uniformly thin](Hyperbolicity.md), the following
conditions are equivalent.

* The set of projected vertices $p(r(i))$ is unbounded.
* The projected sequence is Gromov.
* The [class](ProductBoundary.md) of $r$ has a representative
  entirely in $S$.

In this case the projected sequence belongs to the original class.
In every other case the projection stays in a bounded set, which
may be infinite. This is a statement about representatives in the
ambient graph. It does not require local finiteness or medians.

## How the gate controls products

Put $L=d(o,p(o))$. The gate equation at $y\in S$ gives

$$
0\le (p(x)|y)_o-(x|y)_o\le L.
$$

Indeed twice the difference is $d(o,p(x))+d(x,p(x))-d(o,x)$,
a detour of at most $2L$ by routing through $p(o)$. Taking
$y=p(r(j))$ shows that the projected sequence is Gromov exactly
when it passes the mixed test with $r$. This part works for any
input sequence and needs no thin-triangle bound.

Also $(x|y)_o\le d(o,p(x))$ and
$(x|p(x))_o\ge d(o,p(x))-L$. Suppose projections are unbounded.
Choose indices $f(j)\ge j$ with $d(o,p(r(f(j))))>j$. Deleting
any finite prefix preserves unboundedness. The product of $r(i)$
with $r(f(j))$ tends jointly to infinity, and the product of
$r(f(j))$ with its gate tends to infinity. The hyperbolic product
inequality transfers divergence to the mixed products of $r(i)$
with $p(r(f(j)))$. Thus the reindexed projections form a
representative in $S$.

Conversely, a representative in $S$ passes the direct mixed test
with $r$ by hyperbolicity. The upper bound forces $d(o,p(r(j)))$
to tend to infinity. Apply the same product inequality with
$f(j)=j$ to see that the full projection passes the mixed test.
Every Gromov sequence is unbounded by taking equal indices.

## Two projections

On the square grid take $r(n)=(0,n)$ for even $n$ and $(n,n)$
for odd $n$. At the origin the second coordinate contributes
$\min(i,j)$ to the product and the first contributes a nonnegative
amount. Projecting to the horizontal axis is unbounded but returns
to the origin at every even index. This rules out dropping
hyperbolicity in the equivalence above.

On the [line times an infinite star](StarBall.md), projecting to
the rail of centres preserves every Gromov sequence's class. This
also follows from displacement at most one. The test at $(0,0)$ uses the
[wall criterion](GateClass.md) to check that the projection is
Gromov. Equality of classes then follows by the mixed test.

## Lean results

[GateSequence](../GGT/Ends/GateSequence.lean) defines
`SimpleGraph.GromovBoundary.Represented`. Use
`IsGate.shares_iff_projected`, `shares_of_represented`,
`represented_iff_unbounded` and `projected_iff`.
The [tests](../GGTTest/Ends/GateClassTest.lean) prove the grid
obstruction and preservation of the Gromov test on the rail.
