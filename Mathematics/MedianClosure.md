# Can repeated medians reach a given vertex?

**Source.** Bandelt, Chepoi and Eppstein,
[paragraph following Proposition 6, p. 10](https://arxiv.org/pdf/0905.4537#page=10),
recall the criterion for general median graphs, citing earlier work of
Bandelt, Bergman and van de Vel (their references 5, 19 and 59).
Proposition 6 itself deals with finite squaregraphs. We prove the general
criterion by minimising two distances and relate it to the test for
retaining pairs of wall labels.

## Two halfspaces at a time

Let $G$ be a [median graph](Medians.md) and $S$ a set of vertices.
Form its **median closure** by starting with $S$ and repeatedly taking
the median of three vertices already obtained. Membership always uses
finitely many operations.

A vertex $y$ belongs to this closure exactly when **every pair of
halfspaces containing $y$ has a common point in $S$**. A halfspace and
its complement each contain the interval between any two of their own
vertices. We allow the whole graph and the empty set as halfspaces,
and allow the same halfspace twice.

For necessity, if a median lies in a halfspace, at least two inputs
lie there. Otherwise two inputs in the complement would force the
median into the complement. For two halfspaces, the two sets of at least
two inputs overlap. Follow a common input back through the calculation
until reaching a point of $S$.

## Why the test suffices

The test with the whole graph twice makes $S$ nonempty.
Use [wall coordinates](MedianTest.md) counting distance exactly.
The [edge semicubes](../GGT/Metric/Semicube.lean) supply one such choice
even for infinite median graphs. Write $C$ for the median closure.
Choose $x$ in $C$ nearest to $y$. Suppose some label $i$ separates them.

On the $y$ side of label $i$, choose a point $a$ of $C$ nearest to $x$.
Such points exist by testing that side twice. Both minima exist because
graph distances are natural numbers.

For every $b$ of $C$ on this side, the median of $a,b,x$ belongs to
$C$, lies on this side, and lies between $x$ and $a$. Hence it equals
$a$ by minimality. This puts $a$ between $x$ and every such $b$.
In other words, $a$ is a [gate](Gates.md) from this particular $x$
to the part of $C$ on the chosen side. We never assume $C$ is convex.

By the [forced-label rule](GateWalls.md), every label $j$ that changes
from $x$ to $a$ must change from $x$ to every such $b$. Test the
$y$ sides of $i$ and $j$ together. Their common point in $S$ is one
possible $b$, so $y$ must also differ from $x$ on $j$. Thus every change
towards $a$ is towards $y$. This puts $a$ on the interval from $x$ to
$y$, strictly closer to $y$. The contradiction shows $x=y$.

For nonempty $S$, testing just the labelled sides therefore suffices.
If the label set is empty, that version of the test says nothing. A
one-vertex graph with no labels and no starting vertices shows why we
keep the nonemptiness condition.

## One operation need not suffice

[The example before Proposition 6](https://arxiv.org/pdf/0905.4537#page=10)
requires two rounds in a squaregraph. Here is a different example.
In the integer four-dimensional grid start with the binary rows with
at most two ones. For every two axis thresholds we can reproduce the
answers of $1111$ by putting ones only on the axes asked about.
Yet three starting rows contain at most six ones in total. To have
median $1111$ they would need at least eight.

Two rounds suffice. Each of $1110,1101,1011$ is a median of three
starting rows, obtained by replacing each of its ones in turn by zero.
Their median is $1111$.

## A link to the wall dual

For any map into the vertex set of a median graph from a nonempty
domain, the image generates the graph by medians precisely when it
[realises every pair of wall tests](HoneycombDual.md). This is also
the condition that retains all consistent choices under restriction.
For instance, the [four slopes on a square lattice](SquareSlopes.md)
generate the full four-grid. The test alone does not give the number
of operations required.

## Lean results

* [MedianClosure](../GGT/Metric/MedianClosure.lean) defines
  `SimpleGraph.MedianClosure`. Use `MedianClosure.pair` for necessity,
  `MedianClosure.gate` for the projection,
  `IsMedianGraph.medianClosure_iff` for all halfspaces and
  `IsWallMap.medianClosure_iff` for a chosen family of labels.
  `WallDual.realizesPairs_iff_medianClosure` treats the image of a map.
* [MedianRounds](../GGT/Examples/MedianRounds.lean) proves
  `MedianRounds.generated` and `no_single`. The
  [checks](../GGTTest/Metric/MedianClosure.lean) prove the two-round
  construction, the empty-set example and the four-slope application.
