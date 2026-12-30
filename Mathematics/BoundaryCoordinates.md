# Does the direction depend on the labels?

**Sources.** Ovchinnikov,
[Proposition 5.1 and Lemmas 5.1–5.2](https://arxiv.org/pdf/0704.0010#page=14),
discards constant coordinates and identifies the unordered cuts of the
remaining coordinates with pairs of opposite semicubes. Chen, Poulin,
Tao and Tserunyan use intrinsic halfspaces to describe the Roller boundary
in [Definition 2.57 and footnote 9](https://arxiv.org/pdf/2308.13010v2#page=18).
We compare choices in two supplied coordinate systems on the same graph.

On the integer line, choose $x > i$ for every integer $i$. In the
[threshold coordinates](GateWalls.md) this means selecting every label.
Now give each label the opposite meaning, $x \le i$, and add one extra
label that holds everywhere. The same choice selects just the extra label.
Can we still recognise it?

## Keep the sides

Suppose a connected graph has two [exact wall maps](Walls.md). For each
map a vertex gives a row of labels. An edge changes one label, and distance
counts the labels that differ. Allow rows to be infinite. To compare with
the finite subsets in Ovchinnikov, toggle all labels in the row of one
fixed vertex. Now each row has size equal to distance from that vertex.

An active label has both a positive and a negative example. Along a walk
between them some edge changes the label. If that edge runs from $u$ to
$v$, the vertices agreeing with $u$ on the label are exactly the vertices
closer to $u$ than to $v$. This is the same [semicube](MedianTest.md)
in either labelling. For the sign, compare
[Ovchinnikov, §8, p. 34](https://arxiv.org/pdf/0704.0010#page=34).
If $v$ adds a label to the row of $u$, the side containing $u$ omits it.
Take the edge from $\varnothing$ to $\{p\}$. The first endpoint is
closer to itself, and its row omits $p$. The same test reads off
[reflection sides](ReflectionSides.md) in the Cayley graph of a Coxeter
group with its simple generators.

A choice is **consistent** if any two selected sides meet, even for a
repeated label. Keep the family of selected vertex sets and include the
whole graph in that family. For each new label, answer yes exactly when
its positive side belongs to the family.

* For an active label one of its two sides was selected. They cannot
  both have been selected because they are disjoint.
* For a constant label there is only one possible answer. Including the
  whole graph handles this case even if there were no old labels.

Each new selected side thus belongs to the old family. Changing back
cannot introduce an opposite answer, since that would put disjoint sets
in the original family. This proves reversibility and equality of the
families. It also proves uniqueness and independence of any intermediate
labelling. A vertex still represents the same vertex.

## What happens at infinity?

Discard the choices realised by vertices. This leaves a bijection on
boundary choices. A finite restriction cuts out a **sector**, the
intersection of its selected sides. Exactly the same set occurs as a
sector in the other labelling. A full side can be dropped, so the
numbers of labels used need not agree.

Now assume the graph is [median](Medians.md). The [end of a choice](WallEnds.md)
is determined by the components containing its sectors after finite
vertex deletions. The bijection therefore preserves the actual end,
even without local finiteness. The correspondence is characterised by
the chosen sides. Equality of ends alone can lose information.

## Lean results

[WallRelabel](../GGT/Metric/WallRelabel.lean) proves
`IsWallMap.exists_crossing`, `WallDual.chosen_relabel`,
`relabel_relabel`, `relabel_vertex` and `relabel_trans`.
[BoundaryCoordinates](../GGT/Ends/BoundaryCoordinates.lean)
builds `WallDual.Boundary.equiv`. Use `equiv_eq_iff` for uniqueness,
`sector_of_chosen_subset` for finite restrictions and `toEnd_equiv`
for the comparison with ends.

The [proof tests](../GGTTest/Ends/BoundaryCoordinates.lean) check
the reversed thresholds with an extra constant and compare thresholds
with rooted tree edges for every root on the line.
