# When do two subsets share a boundary class?

**Source.** Minasyan, [Lemma 9.1, pp. 42–43](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
after Swenson, uses thin triangles to find nearby points of two
quasiconvex subgroups. Here we isolate the geometric step for
arbitrary quasiconvex subsets. The [subgroup step](SubgroupLimit.md)
uses finite word balls separately.

## A common neighbourhood test

Let $D$ be a connected graph with [$C$-thin triangles](Hyperbolicity.md).
Write $N_k(S)$ for all vertices within $k$ of a vertex of $S$.
Fix a basepoint $o$. Write $\Lambda(S)$ for the ambient
[Gromov classes](ProductBoundary.md) having a representative
sequence entirely in $S$. For [quasiconvex sets](Quasiconvex.md)
$S,T$ with constants $Q,R$ respectively,
$$
\Lambda(S)\cap\Lambda(T)
= \Lambda\bigl(N_{2C+Q}(S)\cap N_{2C+R}(T)\bigr).
$$
There is no degree bound. The sets can be disjoint. For example
each of the three rails in the [triangle product](Quasiconvex.md)
is one-dense and thus has every class by [bounded replacement](LimitSet.md).
Two different rails have empty intersection. In general bounded
replacement proves the inclusion from right to left.

## A fixed depth on a long path

Suppose $r$ represents a class in $\Lambda(S)$ and choose a
representative $s$ in $S$. Put $a=s_0$. Fix any integer depth
$n>d(o,a)+2C$. For all sufficiently large $i$, every vertex $z$
at depth $n$ on a shortest path from $o$ to $r_i$ lies within
$2C+Q$ of $S$.

Indeed, choose $i,j$ sufficiently large for $(r_i|s_j)_o>n+C$.
Every shortest path between these two terms stays beyond radius
$n+C$. Thus thinness places $z$ within $C$ of some $w$ on a
shortest path from $o$ to $s_j$. Use thinness again with third
vertex $a$. The path from $o$ to $a$ is too short to come within
$C$ of $w$. Hence $w$ lies within $C$ of the chosen path from
$s_j$ to $a$ that stays within $Q$ of $S$.

If $r$ is a geodesic ray from $o$, the vertex $r_n$ lies on
shortest paths to all later terms. Its tail therefore stays
within $2C+Q$ of $S$. Conversely if its tail stays this close,
replace the terms of that tail by nearby points of $S$.
Shifting along the ray by a fixed number of steps moves each
term by a bounded amount, so this gives the same class.

## Without a geodesic ray

For a class in both sets of classes, apply the fixed depth
statement to the same representative $r$ for both subsets.
Choose depths $n_j=M+j$ beyond both cutoffs. At each depth
choose an index $i_j\ge j$ late enough for both estimates
and for $d(o,r_{i_j})\ge n_j$. A vertex $z_j$ at this depth
on a shortest path to $r_{i_j}$ belongs to both neighbourhoods.
Its product with $r_{i_j}$ is exactly $n_j$. The
[diagonal product test](CoarseProjection.md) now gives the
original class. Neither consistency of the paths as $j$ varies
nor existence of a ray is needed.

## Lean results

[LimitRay](../GGT/Ends/LimitRay.lean) proves
`SimpleGraph.IsQuasiconvex.near_at_depth` and
`represented_iff_near_ray`. In
[LimitIntersection](../GGT/Ends/LimitIntersection.lean)
use `GromovBoundary.represented_neighbourhoods_iff`.
The ray criterion applies whenever the class has a geodesic
representative. In particular, modular graphs with finite
intervals have such representatives by
[ray extraction](ProductBoundary.md).
