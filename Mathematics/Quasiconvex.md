# How far can a path via a nearest point detour?

**Sources.** Gouëzel, [§10, pp. 65–66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=65),
uses one geodesic per pair and proves a detour estimate for nearest
points in a geodesic hyperbolic space. We use vertices, integer
thresholds and an additive error in minimisation. Dowdall, Durham,
Leininger, Russell and Sisto, [Lemma 2.5](https://www.math.vanderbilt.edu/~dowdalsd/papers/HHG_surface-by-surface.pdf#page=6),
give preservation of quasiconvexity under quasi-isometric embeddings
of graphs into a hyperbolic graph.

## One path per pair

In a connected graph call a vertex set $S$ **$Q$-quasiconvex**
if for every pair in $S$ we can choose a shortest path between
them on which every vertex is within $Q$ of some point of $S$.
[Interval convexity](Gates.md) gives this at $Q=0$.
For a nonempty set we can always minimise distance from $x$ by
well-ordering. Allowing error $A$, take any $a\in S$ with
$d(x,a)\le d(x,u)+A$ for all $u\in S$.

Suppose the graph has [$C$-thin triangles](Hyperbolicity.md).
For every $y\in S$ we obtain
$$
d(x,a)+d(a,y)\le d(x,y)+2(A+Q+2C)+1.
$$
An [exact gate](GateSequence.md) has zero detour. Here we can
change the choice of $a$ at every use. Two such choices $a,b$
are at distance at most $3A+2Q+4C+1$. Put $y=b$ in the bound
and use $d(x,b)\le d(x,a)+A$.

## Proof

Round the product $(a|y)_x$ up to an integer $k$. By the
[low product estimate](BoundaryMap.md), the chosen path from $a$
to $y$ has a vertex within $k+2C$ of $x$. Some $u\in S$ is
within $Q$ of that vertex. Thus $d(x,a)\le k+2C+Q+A$.
Twice $k$ is at most twice the product plus one. Substitution
gives the claim.

For a [quasi-isometric embedding](QuasiIsometry.md) into a connected
graph with uniformly thin triangles, the image of $S$ is again
quasiconvex. Apply [finite Morse stability](Morse.md) to the image
of the chosen path. Each point on a shortest target path lies
uniformly close to an image vertex from that path. The upper
distance bound for the embedding then brings us within a uniform
distance of the image of $S$.

## Example and Lean results

In the product of the integer line and a triangle, take the rails
with second coordinate zero or one. Every vertex is within one
of their union. From $(n,2)$ both $(n,0)$ and $(n,1)$ minimise
distance. There is no gate, since a gate would have to equal
both. See the [rail proofs](../GGTTest/Ends/ProjectionTest.lean)
and the [boundary test](CoarseProjection.md).

[Quasiconvex](../GGT/Ends/Quasiconvex.lean) defines
`SimpleGraph.IsQuasiconvex` and `IsNearMinimizer`. Use
`exists_nearMinimizer`, `IsQuasiconvex.detour`, `near_diameter`
and `image`. All error parameters here are natural numbers. The
bounds need no local finiteness and we make no claim of sharpness.
