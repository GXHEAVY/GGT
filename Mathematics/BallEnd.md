# Which directions survive a change of scale?

**Source.** Krön, [§5, p. 9](https://arxiv.org/pdf/math/0010033#page=9),
defines proper metric ends using rays that leave every bounded set.
See [Theorem 5, proof, case 1](https://arxiv.org/pdf/math/0010033#page=11)
for nested components and [Theorem 6](https://arxiv.org/pdf/math/0010033#page=13)
for their relation to quasi-isometries. We work directly with components.
Our result is a bijection of sets. The passage to ray classes and the
topology in Krön's theorem are separate.

## Delete a ball

Take a connected graph with the unit-edge distance. Choose a vertex $o$.
For each natural number $n$ remove the closed ball of radius $n$ about
$o$. Select a component $C_n$ of what remains, with $C_m$ contained
in $C_n$ whenever $n\le m$. Call this family a **ball direction**.
Each selected component reaches arbitrarily far, since it contains
every subsequent selection.

For instance, on the integer line one must consistently choose the
positive side or the negative side. A graph of finite diameter has
no ball directions, however many vertices it contains.

Every such family gives a [vertex end](Ends.md). For a finite
deletion $K$, choose a ball containing $K$ and take the surviving
component that contains the selected component outside the ball.
The nested selections ensure independence of the radius and
compatibility as $K$ grows. Every two selections meet, which
also gives uniqueness.

In locally finite graphs the comparison is a bijection, since the
balls themselves are finite. In general [it can merge or miss
directions](StarBall.md). At an [undominated end](BallEscape.md)
there is always exactly one choice above it.

## Moving between graphs

A map takes one ball direction to another if for each target
radius some entire selected source component maps into the
selected target component. The witness radius may depend on the
target radius. Images are unique because selected components
meet at arbitrarily large radii. Maps satisfying the condition compose.

Suppose adjacent vertices map at distance at most $r$, and points
sufficiently far from the source basepoint map outside any prescribed
target ball. Then every source direction has an image. To handle
target radius $m$, go far enough out that images lie beyond radius
$m+r$. Consecutive images along a source path can be joined by
shortest paths avoiding the ball of radius $m$. Thus an entire
selected component maps into one component. These target choices
are nested by the same common-vertex argument.

A [quasi-isometric embedding](QuasiIsometry.md) satisfies both bounds.
A quasi-isometry gives a **bijection** because its quasi-inverse
induces the inverse map. Indeed, a self-map moving vertices by at
most $r$ fixes each ball direction. Points outside radius $m+r$
can move back at most $r$ along shortest paths and remain in the
same component outside radius $m$. Taking the identity with different
basepoints also shows independence of the basepoint.

## Lean results

* [BallEnd](../GGT/Ends/BallEnd.lean) defines `SimpleGraph.BallEnd`,
  `BallEnd.LiesOver` and `BallEnd.toEnd`.
* [BallMap](../GGT/Ends/BallMap.lean) defines `SimpleGraph.MapsBallEnd`.
  Use `Connected.exists_mapsBallEnd`,
  `Connected.exists_mapsBallEnd_of_embedding`,
  `Connected.mapsBallEnd_of_bounded` and `Connected.exists_ballEnds_equiv`.
* [BallEscape](../GGT/Ends/BallEscape.lean) proves
  `BallEnd.bijective_toEnd` in the locally finite case.
  The [tests](../GGTTest/Ends/BallEnd.lean) compare the two kinds
  of direction on infinite graphs.
