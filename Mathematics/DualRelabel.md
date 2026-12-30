# Does a change of labels preserve the dual graph?

**Source.** Nica, [§4, pp. 303–304](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7),
counts complementary halfspaces in pairs. His
[Proposition 4.11, p. 307](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=11)
extends morphisms of spaces with walls to median morphisms. We compare
two exact labellings of one connected graph. Once their cuts are
identified, the comparison is the identity on the underlying vertex set.
The two coordinate maps can take values in different label types.

## A test on two added vertices

The [six-cycle](Medians.md) admits a three-bit description. Its
[dual graph](WallDual.md) adds two corners to make a cube. The missing
rows are $\{1\}$ and $\{0,2\}$. They differ on three walls.

Move the root from vertex 0 to the opposite vertex 3. Label each cut
by the set of vertices on its side away from the new root, as in the
[construction from neighbours](MedianTest.md). Three of the 64 subsets
of the six vertices are active labels.

| Old bit | New positive side |
| --- | --- |
| 0 | $A=\{0,4,5\}$ |
| 1 | $B=\{0,1,5\}$ |
| 2 | $C=\{0,1,2\}$ |

All three signs reverse. The missing rows become $\{A,C\}$ and
$\{B\}$. They still differ on three walls. The first is still next
to the image of vertex 0, whose new row is $\{A,B,C\}$.

## Counting a changed wall once

Take any two consistent choices $s,t$ in a connected graph with
[exact wall coordinates](Walls.md). Write $F(s)$ for the family of
[chosen sides](BoundaryCoordinates.md), including the full vertex set.
There is a bijection

$$
s \mathbin{\triangle} t \longrightarrow F(s) \setminus F(t)
$$

sending a disputed label to the side picked by $s$. On a disputed label
$t$ picks the complement. It cannot also pick the original side because
its sides meet pairwise. Conversely a selected side missing from $F(t)$
must come from a disagreement. Constant labels never contribute.

To see injectivity, each disputed side and its complement contain
vertices by consistency. A walk between them crosses the cut. Since
an edge changes just one label, two distinct labels cannot give this
same nontrivial cut.

Changing coordinates preserves the two families. The bijection thus
matches all disputed labels between the two descriptions, even when
there are infinitely many. Counting both families' contributions to
the symmetric difference would count each changed wall twice.

## Changing the base vertex as well

A dual vertex differs on finitely many labels from the chosen base
vertex. Any two base vertices differ on finitely many labels since the
graph is connected. So we may change bases freely. The comparison
preserves finite differences and their sizes, hence the dual distance
and in particular adjacency. Each original vertex maps to the same
original vertex in the other description. No median assumption on the
original graph is needed.

[DualRelabel](../GGT/Metric/DualRelabel.lean) proves `WallDual.bijOn_diff`
and constructs `diffEquiv`. The set equivalence keeps the infinite case
separate from finite cardinal arithmetic. Use `relabel_edgeSides` for
the row based at a specified vertex, `dist_moveVertex` for distances and
`changeIso` and `changeIso_principal` for the graph isomorphism. The
[six-cycle proof tests](../GGTTest/Metric/DualRelabel.lean) check both
translated rows, the adjacency at 0 and the distance three.
