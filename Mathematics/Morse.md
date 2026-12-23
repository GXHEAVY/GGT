# From stability of paths to hyperbolicity of groups

[Gouëzel, *Gromov hyperbolic spaces in Isabelle*, §11 and p. 85](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=68)
explains stability of quasi-geodesics and invariance under quasi-isometry.
[Löh, §6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174)
uses this to define hyperbolicity of a group. We work on vertices of
connected graphs, with no degree bound needed for the stability theorem.

## The discrete Morse lemma

In a graph with $C$-thin triangles, take a sequence $f(0),\ldots,f(n)$
with jumps of length at most $A$. Suppose also that

$$
|i-j|\le A\big(d(f(i),f(j))+1\big).
$$

The second condition limits backtracking. A long stretch of indices cannot
fit into a small ball. These conditions define `SimpleGraph.IsQuasiGeodesic`.
For example, the [even integers](../GGTTest/Tree/Morse.lean) in order,
starting at zero, satisfy them with $A=2$.

[The discrete Morse lemma](../GGT/Metric/Morse.lean) says there is a single
$M$ such that each vertex of any shortest walk between the endpoints is
within $M$ of the sequence and vice versa. The same $M$ works for every
length $n$ and sequence with these constants.

### Removing the dependence on length

[Hensel, Przytycki and Webb, Proposition 4.2](https://arxiv.org/pdf/1301.5577#page=4)
apply a subdivision estimate to a short portion of a path. Here is how we
adapt that idea.

Suppose every vertex between the endpoints is within $R$ of the sequence.
The distance between the endpoints gives an initial bound. Take such a
vertex $z$ and go out on a shortest route through $z$ in each direction
for $R+2C+1$ steps, stopping earlier at an endpoint. Call the resulting
vertices $a,b$. Choose sequence vertices $f(i),f(j)$ within $R$ of them.
At an endpoint use the endpoint itself.

Moving $a$ to $f(i)$ leaves $z$ within $C$ of a shortest route from
$f(i)$ to $b$. Indeed, when $a$ moves, $z$ is too far from the short
connecting side for that side to witness thinness. Moving $b$ in turn
costs at most another $C$. So $z$ lies within $2C$ of a shortest route
between $f(i)$ and $f(j)$.

Each of these sequence vertices is within $2R+2C+1$ of $z$. Hence the
number of intervening steps is at most $A(4R+4C+3)$. If this is at most
$2^k$, [subdivision](Hyperbolicity.md#detours-around-a-shortest-route)
gives a new bound $kC+A+2C$ on the distance from $z$ to the sequence.

Set $r(k)=kC+A+2C+k$. Choose $K$ so that for all $k\ge K$,
$A(4r(k+1)+4C+3)\le 2^k$. Such a $K$ exists since the left side is linear
in $k$. The preceding argument turns a bound $r(k+1)$ into a bound $r(k)$.
Start high enough to cover the endpoints' distance and descend to $r(K)$.
This leaves a bound depending only on $A$ and $C$.

### The reverse direction

Follow a shortest walk and choose nearby sequence indices, using $0$ and $n$
at its ends. If the distance bound is $R$, adjacent vertices give indices
at most $A(2R+2)$ apart. Every skipped index is within that many steps of
a chosen index. Since each step costs at most $A$, the reverse distance is
at most $A^2(2R+2)+R$. This argument allows the indices to move backwards.

## Transferring triangles

[Gouëzel, p. 85](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=85)
gives the metric transfer principle. In the [graph proof](../GGT/Metric/Hyperbolicity.lean)
a quasi-isometric embedding sends each shortest walk to a quasi-geodesic
with common constants. Compare the three image paths to shortest walks
between their endpoints. From an image vertex, travel at most $M$ to a
shortest side, at most $C$ to a different side and at most $M$ back to
an image vertex. The lower distance control of the embedding pulls this
bound back to the original graph. A quasi-isometry gives the converse by
the same argument applied to a coarse inverse.

## What changes for a group?

[Löh, §6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174)
starts with a finite generating set. The identity is a quasi-isometry for
any two finite generating families. Hence [`Group.WordHyperbolic`](../GGT/Metric/WordHyperbolic.lean)
can be tested on any one of them. The numerical error can change.

- [Finite-rank free groups](../GGT/FreeGroup/Hyperbolicity.lean) pass the
  test in the free basis. All finite groups pass by bounded diameter.
- [Graph Švarc–Milnor](../GGT/GroupAction/Hyperbolicity.lean) lets us use
  any connected locally finite graph on which the group acts by automorphisms
  with finitely many vertex orbits and finite vertex stabilisers.
- [Lattices](../GGT/Examples/HyperbolicLattices.lean) pass exactly in ranks
  zero and one. Rank one acts by even translations on the line. In higher
  rank the [diamonds](Trees.md) obstruct every finite generating family by
  invariance. In fact no such lattice embeds quasi-isometrically into a
  word-hyperbolic group. This statement concerns distance distortion and
  does not by itself exclude arbitrary subgroup embeddings.
- Finite-index embeddings preserve the answer. Thus the [wallpaper group
  p4](WallpaperP4.md) fails because its translation lattice has rank two.
  Every finitely generated virtually abelian group contains a lattice of
  finite index. For an infinite such group the rank-one case is exactly the
  [two-ended case](TwoEnds.md). Including the finite groups, the hyperbolic
  ones are precisely the virtually cyclic ones.

See the [Lean examples](../GGTTest/Tree/WordHyperbolic.lean) for arbitrary
finite generating families and the obstruction to embedding the plane in a
free group.

## Bass–Serre examples

[Löh, Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
and [*Groups acting on trees*, Theorems 4.3, 4.7 and 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
give a second way to supply a hyperbolic graph. Suppose the graph is a
locally finite tree with finitely many vertex orbits and a finite stabiliser
at the chosen base vertex. Its zero product error and the orbit comparison
prove word hyperbolicity of the acting group.

[The applications](../GGT/BassSerre/Hyperbolicity.lean) cover free products
of two finite groups, two-factor amalgams of finite groups and HNN extensions
with finite base. Even for noninjective maps into the factors, the two-factor
pushout uses the actual images as the vertex groups and these remain finite.
No branching assumption is needed. The [examples](../GGTTest/BassSerre/Ends.lean)
include both a line and a branching tree. For an infinite vertex stabiliser
the orbit argument no longer supplies a quasi-isometry.
