# How many grid directions can one plane supply?

**Sources.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4),
recalls how curves of $n$ distinct slopes on a torus give a cubulation
with $n$ grid directions. We study integer thresholds on an additive
group. Hruska and Wise, [Construction 3.2(2)](https://arxiv.org/pdf/1209.1074#page=16),
[Remark 3.5 and the discussion after Proposition 3.8](https://arxiv.org/pdf/1209.1074#page=17),
explain the finite-change condition and the danger of duplicate walls.

## Four directions in the plane

Start with the [square lattice with quarter-turns](WallpaperP4.md)
of [Huang, Case 2.6.1](https://digicoll.lib.berkeley.edu/record/313094/files/2025Spring_Huang_Siqi.pdf#page=34).
Record the four integers

$$
F(x,y)=(x,y,x+y,x-y).
$$

Each entry cuts the lattice into two sides at each integer threshold $k$.
The positive side means that entry is strictly greater than $k$.
Read the directions of the level lines from the kernels of the four forms.
A quarter-turn sends the list $(a,b,c,d)$ to $(-b,a,d,-c)$, so it preserves
the family of cuts up to exchanging sides. A sign change sends the positive
side at $k$ to the negative side at $-k-1$.

The last two entries always have the same parity. They cannot equal
$(0,1)$ simultaneously. Nevertheless **every pair of side choices possible
in the full four-dimensional grid occurs in the plane**. The distinction
matters because the [dual graph](WallDual.md) tests two sides at a time.
The dual here is the entire four-dimensional grid.

## An exact test for threshold pairs

Take a family of homomorphisms $F_i:A\to\mathbb Z$ on an abelian group.
Every pair of threshold tests on an arbitrary integer tuple can be matched
by some point of $A$ exactly when both conditions hold.

1. Every $F_i$ is onto.
2. For every $i\ne j$ there is a $u$ with $F_i(u)=0$ and $F_j(u)>0$.

For necessity, matching the tests at $k-1$ and $k$ on the same axis
forces the value $k$. On distinct axes, take a point $v$ positive on both
and a point $w$ positive on $i$ and nonpositive on $j$. Then

$$
u=F_i(w)\,v-F_i(v)\,w
$$

is zero on $i$ and positive on $j$.

Conversely, first match the value on $i$. This settles both tests if
the axes agree. Otherwise add or subtract a sufficiently large multiple
of $u$ to meet the second test without changing the first value.
For example, on the diagonals, moving by $(1,-1)$ fixes the sum and
increases the difference by two. Crossing the threshold is enough.

For finitely many forms, the [pair criterion](HoneycombDual.md)
identifies the dual with the full grid. We use choices that differ
from the choices at a basepoint on finitely many labels. Hruska and
Wise require this at every point. Here it suffices to check one. Two
points disagree on finitely many thresholds on each of the finitely
many axes, so changing the basepoint preserves the condition.

The criterion does not require the forms to separate points of $A$. In general the
map into the dual can identify points. The theorem concerns preservation
of the specified pairs and does not classify abstract graph isomorphisms
when the test fails.

For example the coordinate $2x$ skips odd levels. Two copies of $x$ forbid opposite
choices at the same threshold. Neither example satisfies the test.
In the square example each form is onto and its kernel contains a vector
on which the other three are nonzero. Negate the vector when needed.

## Three distances on the same orbit

The distance between two image points in the dual is the sum of the
absolute changes in the four entries. Write $w$ for this count of
separating walls and $d$ for ordinary square-grid distance.
Then $2d\le w\le 3d$. Indeed, for coordinate differences $a,b$,
the two extra terms sum to $|a+b|+|a-b|=2\max(|a|,|b|)$.
Moving one unit east costs three walls. Distinct sites are never
adjacent in the dual. Adding these directions changes the metric,
so [invariance under relabelling](DualRelabel.md) does not apply.

The [Schreier graph](SchreierBalls.md) allows a quarter-turn in one
move, alongside translations east and north and the inverse moves.
For $n>0$, compare $(n,0)$ with $(0,n)$. A turn joins the two points
in one move. The square-grid distance is $2n$. The four entries change
by $-n,n,0,-2n$, so the dual distance is $4n$.
Thus even pairs one Schreier step apart can have unbounded wall distance.
Compare the [honeycomb rank calculation](HoneycombRank.md), where the
principal map preserves the original graph distance exactly.

This is a calculation on vertices. We do not construct curves on a
torus or a filled cube complex.

## Lean results

* [IntegerSlopes](../GGT/Metric/IntegerSlopes.lean) proves
  `IntegerSlopes.pairs_iff`, `dualIso`, `dualIso_point` and `dist_point`.
* [SquareSlopes](../GGT/Examples/SquareSlopes.lean) gives
  `WallpaperP4.four_pairs`, `missing_values`, `coords_turn`, `fourIso`,
  `distance_bounds` and `turn_distances`.
* The [tests](../GGTTest/Examples/SquareSlopes.lean) reject a missing level
  and a repeated form. They evaluate the wall counts for the east step
  and for the quarter-turn at $n=7$ as 3 and 28.
