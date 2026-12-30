# How does a wall choice determine a Gromov class?

**Sources.** Beyrer and Fioravanti, [§2.4, p. 18](https://arxiv.org/pdf/1810.08087#page=18),
count the hyperplanes separating a basepoint from both arguments
of a product. Compare Oyakawa, [Lemmas 5.3 and 5.4](https://arxiv.org/pdf/2509.04613v2#page=21),
for a map defined using rays in the hyperbolic case. His surjectivity
statement in Lemma 5.4 assumes uniform local finiteness. We use the
[generated equivalence of sequences](ProductBoundary.md).

## A choice may involve uncountably many labels

Let $D$ be a [median graph](Medians.md), $o$ a vertex and $W$
an exact system of [wall coordinates](Walls.md). Write
$A_x=W(x)\mathbin{\triangle}W(o)$ for the labels separating
$x$ from $o$, and $A_b=b\mathbin{\triangle}W(o)$ for a
[nonprincipal choice](WallEnds.md) $b$. The latter is infinite.
We construct a surjection from such choices to Gromov classes.
We impose no countability, local finiteness or hyperbolicity assumption.

The vertex product $(x|y)_o$ equals the number of labels in
$A_x\cap A_y$. Indeed this intersection is exactly the set of
labels separating $o$ from the median of $x,y,o$, by majority.
Adding the three interval equalities gives the formula.

Say that a sequence **samples** $b$ if, for each $k$, there is a
finite set of more than $k$ labels in $A_b$ on which every
sufficiently late term agrees with $b$. The set can depend on $k$
but must work for the entire tail. To construct such a sequence,
choose one finite set for each $k$. At step $n$ require agreement
on the first $n+1$ sets. Finite Helly supplies a vertex. One can
also impose agreement on any additional fixed finite set.

Every sample is a Gromov sequence by the product formula. Two
samples of the same choice define the same class. Construct a third
sample using the union of their requests at each stage. Its mixed
products with either original sample tend jointly to infinity.
This defines the map. In particular two choices with infinitely
many common separating labels have equal images, since we can
make all requests among these common labels. This applies whenever
the two choices differ only finitely.

## Why the map is onto

Take a Gromov sequence $r$ and an ultrafilter on the indices
containing every tail. Taking the chosen side of each label on
an ultrafilter-large set gives a consistent choice $b$. Every
finite list of its requirements holds on a large set.

Suppose $b=W(y)$ for a vertex $y$. Choose $N$ so that the products
of all pairs of terms from index $N$ onwards exceed $d(o,y)$.
Some $r(n)$ with $n\ge N$ agrees with $y$ on the finite set
$A_{r(N)}$. The common labels of $r(n)$ and $r(N)$ are therefore
a subset of $A_y$, contradicting the product bound.

Choose requests for $b$ as before. For each $n$ choose $f(n)\ge n$
so $r(f(n))$ meets the requests through stage $n$. This sequence
samples $b$. It passes the mixed test with $r$ because the
original sequence is Gromov. Thus the class of $r$ occurs.

## Directions and an example

The [ball direction of a choice](WallBall.md) is the direction
of its Gromov class. For a closed ball of radius $k$ choose a
sector inside the prescribed component. Intersect it with the
sector for the sample's request of more than $k$ labels. A vertex
in both sectors has product greater than $k$ with every late term.
The shortest paths joining it to those terms avoid the ball.

In the [cube of finite subsets](MedianDepth.md) of any infinite
set, choices correspond to infinite supports. From the empty vertex
every such choice shares infinitely many labels with the all-positive
choice. The entire Gromov boundary is therefore a singleton. For
uncountably many labels no sequence of finite subsets can eventually
include each label, since their union is countable. The sample
condition avoids that requirement. For a converse to the
finite-difference criterion see [fibres under thin triangles](WallFibre.md).

## Lean results

* [CommonWalls](../GGT/Ends/CommonWalls.lean) proves
  `SimpleGraph.IsWallMap.common_count` and `common_bound` and defines
  `SimpleGraph.WallDual.Boundary.Samples`.
* [WallClass](../GGT/Ends/WallClass.lean) proves `Samples.eq`,
  defines `toGromov` and proves `toBallEnd_toGromov`,
  `toGromov_eq_of_infinite` and `toGromov_eq_of_finite`.
* [WallLimit](../GGT/Ends/WallLimit.lean) proves `exists_limit`
  and `toGromov_surjective`. The [tests](../GGTTest/Ends/WallBoundaryTest.lean)
  include the singleton calculation for every infinite label type.
