# What does branching tell us about distance?

**Sources.** Tim Riley's [*What is amenability?*, pages 5–7](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=5)
motivates measuring boundaries of arbitrary finite sets.
[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Example 47](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=24)
give the tree isoperimetric bound for minimum degree at least three.
We prove the lower bound by rooting the tree. Druţu and Kapovich,
[*Geometric Group Theory*, §6.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=197)
define median points. Clara Löh's
[Proposition 6.2.17 and Example 6.3.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173)
connect tree triangles to hyperbolicity. We work throughout with graph vertices
and unit edge distances. Löh also considers points inside the edges.

## What if we replace a ball by an arbitrary set?

In the [free group on two generators](FreeGroups.md), the first three balls
have 1, 5 and 17 elements. The counts tell us how many neighbours the next
sphere contributes. Could a differently shaped set have very few outside
neighbours relative to its size?

For a finite set $S$, write $\partial S$ for the vertices outside $S$ with at
least one neighbour in $S$. Each such vertex counts once. On the integer line,
$\partial\{-1,1\}=\{-2,0,2\}$. The middle vertex touches both points.
Every nonempty integer interval has just two outside neighbours, however long
the interval gets.

Root a tree at any vertex. Each edge moves one step closer to the root or
one step farther away. A vertex can have at most one neighbour closer to
the root, since the shortest path to the root is unique. If all degrees
are finite and at least $k+2$, every vertex has at least $k+1$ children.
Different parents have disjoint sets of children. So the vertices in $S$
have at least $(k+1)|S|$ distinct children between them. At most $|S|$
are in $S$. This proves

$$
|\partial S| \ge k|S|.
$$

No connectedness assumption on $S$ was used. For a free basis of size $d$,
the degree is $2d$ by the first sphere count. In rank two, the outside
boundary is at least twice the size of the set. This is a geometric estimate.
Our [non-amenability proof](FreeGroups.md) uses first letters independently.

## Can two copies of the tree fit within one step?

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Definition 30 and Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19)
relate doubling finite sets to matchings. In a locally finite tree of
minimum degree at least three, take $k=1$ in the boundary estimate.
The closed one-step neighbourhood contains the disjoint sets $S$ and
$\partial S$, so it has at least $2|S|$ vertices.

The [matching argument](Doubling.md#two-copies-of-the-vertex-set) now gives
a bijection from two copies of the vertex set onto one. Each copy of each
vertex can stay put or move to a neighbour. This is an existence proof.
The degree assumption matters. Three consecutive vertices on the integer
line have only five destinations within one step for their six copies.

```lean
import GGT.Metric.Doubling
open SimpleGraph

example {V : Type*} {D : SimpleGraph V} [D.LocallyFinite] (h : D.IsTree)
    (degree : ∀ x, 3 ≤ (D.neighborSet x).ncard) :
    ∃ f : Bool × V ≃ V, ∀ p, D.dist p.2 (f p) ≤ 1 := by
  refine (h.connected.doublesAt_iff 1).mp
    (h.connected.doublesAt_of_expansion (by decide : 0 < 1) ?_)
  intro s
  simpa using h.mul_ncard_le_externalBoundary (k := 1) (fun _ ↦ Set.toFinite _)
    degree s.finite_toSet
```

## Where three paths meet

For the corresponding projection in a median graph see [gates](Gates.md).

Let $[x,y]$ be the set of vertices on shortest paths from $x$ to $y$.
In a tree there is exactly one simple path between them. Going by way of
a third vertex and erasing detours must recover this same path. Hence
$[x,y]\subseteq [x,z]\cup[z,y]$.

A vertex set is convex if it contains the interval between any two of its
vertices. A nonempty convex set has a unique nearest vertex $m$ to a given
vertex $z$, even when the set is infinite. To see why, minimise the integer
distance. If $z$ lies outside the set, the first step from $m$ towards $z$
leaves it. For any other point $y$ of the set, the path from $z$ to $y$
must pass through $m$. Otherwise the paths to $m$ would meet sooner,
giving a closer point of $[m,y]$. This also proves uniqueness. Applying
the distance equality twice shows that nearest-point projection cannot
increase distances.

Project $o$ onto $[x,z]$. The resulting **median** $m$ is the unique vertex
common to all three sides. For example, in a free basis $a,b$, the paths
from the identity to $ab$ and $ab^{-1}$ agree through $a$ and then split.

```text
         ab
        /
1 ──── a
        \
         ab⁻¹
```

The length of their common part is exactly the Gromov product

$$
(x\mid z)_o=\frac{d(o,x)+d(o,z)-d(x,z)}2=d(o,m).
$$

In this example it is one. The formula includes repeated endpoints.
The [median graph theorem](Medians.md#start-with-a-tree-and-a-grid)
extends the meeting point construction to Cartesian products of trees.

## A distance test that distinguishes the tree from a lattice

For any fourth vertex $y$, the median above lies on $[x,y]$ or $[y,z]$.
Splitting distances there and using the triangle inequality gives

$$
d(o,y)+d(x,z)\le\max\{d(o,x)+d(y,z),\,d(o,z)+d(x,y)\}.
$$

Equivalently, $(x\mid z)_o\ge\min\{(x\mid y)_o,(y\mid z)_o\}$.
This is zero-hyperbolicity in the Gromov product convention. In any
pseudometric space an error of $\delta$ in the product inequality corresponds
to an error of $2\delta$ in the distance sum.

For [simultaneous unit steps](FiniteIndexGrowth.md) on the integer lattice,
take the four tips of a diamond in two coordinates.

| $o$ | $x$ | $y$ | $z$ |
| --- | --- | --- | --- |
| $(n,0)$ | $(0,n)$ | $(-n,0)$ | $(0,-n)$ |

Opposite points are $2n$ apart. Adjacent tips are $n$ apart since we may
move both coordinates at once. The inequality would require
$4n\le 2n+2\delta$. Choosing $n>\delta$ defeats any fixed error.

The tree result applies to the standard free basis, even an infinite one.
The lattice calculation applies to the specified cube generators in every
rank at least two. The [graph Morse lemma](Morse.md) transfers the
answer to every finite generating family in the finitely generated cases.

## Reusing the proofs

- [Intervals](../GGT/Tree/Interval.lean) connects `SimpleGraph.vertexInterval`
  to Mathlib's path support. [Projection](../GGT/Tree/Projection.lean) proves
  `existsUnique_nearest`, `dist_nearest_le` and `existsUnique_median` under `SimpleGraph.IsTree`.
- [Expansion](../GGT/Tree/Expansion.lean) proves `IsTree.mul_ncard_le_externalBoundary`.
  The [free group](../GGT/FreeGroup/Expansion.lean) and [integer line](../GGT/Examples/PeriodicLine.lean)
  use the same boundary convention. See the [boundary checks](../GGTTest/Tree/Expansion.lean).
- [Four-point conventions](../GGT/Metric/FourPoint.lean) works independently of
  graphs. [Trees](../GGT/Tree/Hyperbolicity.lean) gives `four_point` and
  `gromovProduct_eq_dist_median`. The [free group](../GGT/FreeGroup/Hyperbolicity.lean)
  and [lattice](../GGT/Examples/LatticeHyperbolicity.lean) results are used
  [side by side](../GGTTest/Tree/Geometry.lean).
