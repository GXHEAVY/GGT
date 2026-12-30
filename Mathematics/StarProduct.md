# Can moving every vertex by one step lose an end?

**Sources.** Krön, [Example 5, Figure 5d](https://arxiv.org/pdf/math/0010033#page=12),
uses a chain of infinite cliques indexed by the integers. His graph
has one vertex end and two proper metric ends. We use a product of
trees to keep the graph median and the projection a gate. For
quasi-isometry we use Löh's [Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97).

## Replace each point of the line by a star

Take the Cartesian product of the integer line with a countably
infinite star of centre $o$. In each column join the leaves to
the centre. Between consecutive columns join matching vertices.
The centres form a copy of the line.

* The product has **one vertex end**, since both factors are
  infinite and connected. The line has **two**.
* Projection to the line is a [quasi-isometry](QuasiIsometry.md).
  It is onto and decreases distance by at most two, the diameter
  of the star. Yet it takes the product end to neither line end.
* Projecting onto the centres inside the product moves each vertex
  by at most one edge. Even this gate fails to fix the product end.
  Delete a single centre in the target. Every component selected
  by the end in the source still meets its column, which projects
  entirely to the deleted vertex.

These conclusions use finite vertex cuts. Compare the
[locally finite invariance theorem](../GGT/Ends/QuasiIsometry.lean).
The example violates local finiteness at every centre. Krön's
[Theorem 6](https://arxiv.org/pdf/math/0010033#page=13) concerns
proper metric ends. We do not compute those here.

## Why wall choices miss the obstruction

Use threshold walls on the line and edge walls on the star.
Deleting the star's centre leaves only singletons, so the star has
no end. A nonprincipal choice of sides would give an end by the
[tree construction](WallEnds.md), so there are no such choices
on the star. By the [product formula](FactorGate.md) every
nonprincipal choice on the product stays nonprincipal. There
really are such choices. Take the positive direction on the line
and the row of the centre on the star.

What fails in the [single-end criterion](LocalGate.md)? Each centre
[dominates](Undominated.md) the product end. Its infinitely many
neighbours meet every cofinite component selected by the end.
The corresponding column approaches the end but contains no
witnesses for all sectors of any one nonprincipal choice.

## Lean results

In [StarProduct](../GGT/Examples/StarProduct.lean), `no_end` and
`no_boundary` concern the star itself. Use `project_boundary`,
`dominates_center`, `displacement` and `quasiIsometry_fst` for
products, and `ends_differ` for the integer example.
The [tests](../GGTTest/Ends/StarProduct.lean) also check a finite
star with one leaf, for which the gate preserves every end.
