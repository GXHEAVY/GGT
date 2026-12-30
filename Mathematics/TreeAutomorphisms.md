# How can an automorphism move a tree?

**Sources.** Figà-Talamanca and Nebbia,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7)
give the classification by minimum displacement. De la Harpe and Préaux
[describe the axis](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10)
as the set of minimum displacement. For the fixed point application see
[*Groups acting on trees*, Exercise 4.14](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).

Let $g$ be an automorphism of a nonempty tree. Each edge has length one.
Every statement below concerns vertices and allows infinite vertex degrees.

| Possibility | Example on the integer line | What stays in place |
| --- | --- | --- |
| A fixed vertex | $x\mapsto -x$ | The vertex $0$ |
| An inversion | $x\mapsto 1-x$ | The edge between $0$ and $1$, with its ends swapped |
| A translation | $x\mapsto x+3$ | The line as a set |

The identity also falls in the first case. The midpoint of the edge in the
second row would be fixed if we filled in the edges. There is no fixed integer.

## From a shortest move to an infinite line

Choose $x$ minimising $d(x,gx)$ and write $m$ for this minimum. It exists
because the distances are natural numbers. If $m=0$, we have a fixed vertex.

Otherwise join $x$ to $gx$ by the unique shortest path. Follow it by its image
under $g$. Could the first edge of the second path undo the final step of the
first? Write $y$ for the first vertex after $x$. Reversal means that $gy$ is
the vertex just before $gx$. If $m\ge 2$, the middle part of the original
path takes $y$ to $gy$ in $m-2$ steps, contradicting minimality. When $m=1$,
reversal says exactly that $g$ swaps the two endpoints.

With no reversal we can repeat the segment in both directions. A walk in a
tree that never immediately reverses always moves farther from its starting
point. The only way to move closer is to take the unique edge back towards
the starting point. Thus the resulting sequence $\ell$ satisfies

$$
d(\ell(i),\ell(j))=|i-j|,\qquad g\ell(i)=\ell(i+m).
$$

The formal construction uses integer division and remainder so that negative
indices land on the appropriate inverse translates.

## Why the axis is unique

The tree hypothesis matters here. See the [grid translation](Gates.md#does-an-isometric-image-have-to-be-convex)
for an automorphism with the same displacement on every parallel line.

Let $a$ be the nearest vertex on this line to a vertex $v$. It exists by the
[projection theorem](Trees.md), since the line is convex. The nearest vertex
to $gv$ is $ga$. Write $r=d(v,a)$. Both cross distances $d(v,ga)$ and
$d(gv,a)$ equal $r+m$. The four-point inequality gives

$$
2(r+m)\le\max\{d(v,gv)+m,\,2r\}.
$$

Since $m>0$, the first term must be at least $2(r+m)$. The path through
$a$ and $ga$ gives the matching upper bound. Hence

$$
d(v,gv)=m+2d(v,a).
$$

The vertices moving the least are precisely those on the line. This determines
the line as a set and its translation length, while leaving the origin free.
The formula also excludes a fixed vertex. If $g$ exchanged adjacent vertices,
both would have to lie on the line and $m$ would be one. A positive shift
cannot return either endpoint after two moves. Finally, an inversion cannot
fix a vertex because adjacent vertices are at different distances from any
chosen root.

## A fixed vertex for a whole group

A finite group acting on a tree has a finite orbit. More generally, take any
nonempty bounded invariant set of vertices. Choose a centre $c$ minimising the
largest distance to that set. If two centres were at distance at least two,
the first step from one towards the other would decrease the radius by at
least one by the four-point inequality. Hence there are at most two centres,
and if there are two they are adjacent.

An automorphism preserving the set permutes its centres. If edge inversions
are excluded, all such automorphisms fix the same centre. In the
[coset tree](BassSerre.md) this locates an entire finite subgroup inside
a conjugate of a single factor.

## Reusing the proofs

- [Lines](../GGT/Tree/Line.lean) gives `SimpleGraph.IsGeodesicLine` and
  `IsTree.dist_of_no_backtracking`.
- [Classification](../GGT/Tree/Automorphism.lean) gives `IsTree.automorphism_cases`
  and `IsTree.translatesLine_of_two_steps`.
- [Axes](../GGT/Tree/Axis.lean) gives `TranslatesLine.displacement`,
  `TranslatesLine.unique` and the mutually exclusive cases.
- [Fixed points](../GGT/Tree/FixedPoint.lean) gives `IsTree.exists_fixed_of_bounded`.
- The [integer line](../GGT/Examples/LineAutomorphisms.lean) and
  [checks](../GGTTest/Tree/Automorphism.lean) cover all three cases.
