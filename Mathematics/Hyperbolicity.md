# Thin triangles on graph vertices

[Sébastien Gouëzel, *Gromov hyperbolic spaces in Isabelle*, pp. 59–60](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=59)
compares points at the same distance along two geodesics from a common
origin. On a graph one can do this for any two shortest walks, even if
there are many choices. We work with vertices and unit steps throughout.

## How long do two paths stay close?

Write $(x|y)_o=(d(o,x)+d(o,y)-d(x,y))/2$. In a tree this measures the
length of the common initial part of the paths from $o$ to $x$ and $y$.
The [same product on a general metric space](../GGT/Metric/ThinTriangles.lean)
still has a useful interpretation if there is a uniform $\delta$ such that

$$
(x|z)_o \ge \min\{(x|y)_o,(y|z)_o\}-\delta.
$$

This is `Metric.HasGromovProductBound`. In the equivalent inequality for
sums of distances the error is $2\delta$.

Take points $p,q$ on the paths to $x,y$ respectively, both at distance
$t\le (x|y)_o$ from $o$. The three products for the successive pairs of
$p,x,y,q$ are at least $t$, since the first and last equal $t$.
Using the inequality twice gives $(p|q)_o\ge t-2\delta$.
But $(p|q)_o=t-d(p,q)/2$, so $d(p,q)\le 4\delta$.

Now take any vertex on a shortest walk from $x$ to $y$. The two parameters
$(y|o)_x$ and $(x|o)_y$ add to $d(x,y)$. From at least one endpoint we
are still within the corresponding parameter. The argument above finds a
vertex within $4\delta$ on the chosen walk from that endpoint to $o$.
[The proof](../GGT/Metric/GraphTriangles.lean) uses the integer distance
already travelled as the index on the other walk. The branching parameter
itself can be a half-integer.

## Why a ladder needs positive error

[Löh, Proposition 6.2.17](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173)
gives the tree case. Take two copies of a tree and join each vertex to its
copy. Projecting onto the tree forgets at most one step. Hence each sum of
two distances decreases by at most two, giving $\delta=1$ on the ladder.
If the tree contains an edge, the edge and its copy form a square. The two
diagonals sum to four while either pair of opposite edges sums to two.
Thus $4\le 2+2\delta$, so the bound is exact.

The [ladder proof](../GGT/Examples/Ladder.lean) works for any tree with
an edge. The [examples](../GGTTest/Tree/ThinTriangles.lean) compute the
optimal bound on the integer ladder and recover exact containment of
each side in the other two on the integer line.

## How far is the opposite side?

[Gouëzel, p. 60, *dist-triangle-side-middle*](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=60)
estimates the distance from $o$ to a geodesic from $x$ to $y$. Write
$a=(x|y)_o$ and $b=(o|y)_x$. For every point $p$ between $x$ and $y$,

$$
a \le d(o,p) \le a + |d(x,p)-b| + 2\delta.
$$

For the lower bound, add the two triangle inequalities through $p$.
For the upper bound, apply the four-point inequality to $d(o,p)+d(x,y)$
and subtract $d(x,y)$. The other two sums give $a$ plus the two possible
signs of $d(x,p)-b$.

On a shortest graph walk take the vertex at index $\lfloor b\rfloor$.
As twice $b$ is an integer, [this vertex](../GGT/Metric/TriangleSide.lean)
is within $a+1/2+2\delta$ of $o$. The half-step is necessary. On the
[complete graph](../GGT/Examples/CompleteGraph.lean) the product bound
holds with zero error, yet for three distinct vertices $a=b=1/2$ and both
vertices on the opposite edge have distance one from $o$.

## The converse for connected graphs

[Gouëzel, pp. 61–62](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=61)
derives a product inequality from the Rips condition. Here the condition
`SimpleGraph.HasThinTriangles D C` says that any vertex on one side is
within $C$ steps of the union of the two other chosen sides.

To see the [discrete converse](../GGT/Metric/Rips.lean), write
$t=\min\{(x|y)_o,(y|z)_o\}$. If $t>C$, choose the greatest integer $n<t-C$
and take the vertex $p$ at depth $n$ on a shortest walk from $o$ to $y$.
Every vertex between $x$ and $y$ is at least $t$ from $o$, hence more than
$C$ from $p$. Thinness forces $p$ within $C$ of the chosen walk from $o$
to $x$. A detour via $p$ therefore adds at most $2C$ to the distance from
$o$ to $x$. The same applies with $z$ in place of $x$. Consequently

$$
d(x,z)\le d(x,p)+d(p,z)\le d(o,x)+d(o,z)-2n+4C.
$$

This gives $(x|z)_o\ge n-2C\ge t-3C-1$. When $t\le C$ the last bound
follows from nonnegativity. Thus uniform thinness and a uniform product
bound are equivalent. The constants need not be optimal.

For a generating family, `Group.Generators.exists_bound_iff_thin` applies
this to its word metric and Cayley graph. The [lattice diamonds](Trees.md)
now [rule out uniform thinness](../GGT/Examples/LatticeTriangles.lean)
for simultaneous unit steps on $\mathbb Z^d$ when $d\ge2$.

## Detours around a shortest route

[Hensel, Przytycki and Webb, Lemma 4.3](https://arxiv.org/pdf/1301.5577#page=4)
use repeated triangle subdivision for paths in the arc graph. The same
argument works for shortest walks in any graph with $C$-thin triangles.

Suppose a walk of length at most $2^k$ joins $x$ and $y$. Choose a vertex
$z$ between $x$ and $y$ and split the walk into two halves. By thinness,
a vertex within $C$ of $z$ lies on a shortest route across one of the halves.
Repeat on that half. After $k$ splits we are within $kC$ of a vertex on
the original walk. Equivalently, avoiding the closed ball of radius $kC$
around $z$ takes more than $2^k$ steps.

[The chain estimate](../GGT/Metric/Detour.lean) allows jumps of length
at most $2R+1$. In the last step every vertex between the two ends of
a jump is at distance at most $R$ from at least one end. The bound becomes
$kC+R$. This is useful when mapping a walk into a second graph, where two
successive images might be several steps apart.
