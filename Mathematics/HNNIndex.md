# What do the two ends of an HNN edge tell us about index?

**Sources.** Yang, [Theorem 4.10, pp. 24–25](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5),
describes the two families of neighbours in the HNN tree.
Conner and Mihalik,
[Lemmas 3.8–3.9, p. 13](https://cdn.vanderbilt.edu/t2-my/my-prd/wp-content/uploads/sites/3054/2019/01/Commensurated2.pdf#page=13),
give commensuration for an ascending extension with finite-index
image. Their stable letter is the inverse of ours. We read both
indices from the stabilisers in the general case.

## Which index is which?

For an isomorphism $\varphi:A\to B$ of subgroups of $G$, use
$tat^{-1}=\varphi(a)$ in the [HNN extension](HNN.md). Identify
the base with $G$. Put $U=G$, $V=tGt^{-1}$. These stabilise the
initial and terminal vertices of the edge from $G$ to $tG$. Then
$$
[U:U\cap V]=[G:B],\qquad [V:U\cap V]=[G:A].
$$
The elements of the base fixing $tG$ form $B$. Conjugating both
stabilisers by $t^{-1}$ sends the terminal vertex to $G$, and the
initial one to $t^{-1}G$. The elements of the base fixing that
neighbour form $A$. This also explains the order in the formulas.

Thus a commensurated base forces both indices to be finite.
Conversely, when both indices are finite the tree has finite
valence, and vertex stabilisers have finite orbits on every sphere
centred at the fixed vertex. Orbit–stabiliser gives commensuration.
The argument works without any generation assumption.

## What survives under an embedding?

Give two extensions finite generating families and suppose there
is a quasi-isometric embedding between them. Use
[coset matches](CoarseIndex.md) with individual Hausdorff bounds.

* If every base coset on each side has a match, both indices are
  finite in the first extension exactly when both are finite in
  the second. Apply the transfer of commensuration.
* If $G$ matches the second base and $tG$ matches its corresponding
  forward neighbour, those two matches alone detect finiteness
  of **each** index separately. Apply the directed comparison to
  the ordered pair and its reverse.

These are tests of finiteness. They give no equality of numerical
indices between extensions.

## Two tests

Take the plane $\mathbb Z^2$ and identify a coordinate axis with
itself by the identity. The base is [q-normal](HNNOverlap.md) since
the axis is infinite. It fails to be commensurated since the axis
has infinite index. With the unit steps and the stable letter,
the base inclusion is isometric. Killing the stable letter gives
a retraction that does not increase word length. Take the whole
plane as the subgroup on the source side and the base on the
target side. Every source coset maps exactly onto the base.
The source subgroup is commensurated, yet the target subgroup
is not. Some target coset therefore lacks a match.

For different indices, take the group of all sequences of integers
under addition. Insert a zero at the front. This identifies the
whole group with the subgroup whose first coordinate is zero.
The first displayed index is infinite and the second is one.
This example tests the algebraic formulas only.

## Lean

[HNNIndex](../GGT/BassSerre/HNNIndex.lean) proves
`BassSerre.HNN.relIndex_forward`, `relIndex_reverse`,
`commensurator_base_iff`, `indices_iff_of_base_matches` and
`indices_iff_of_edge_matches`. Mathlib represents infinite index
by zero in `Subgroup.index` and `Subgroup.relIndex`.
The [tests](../GGTTest/BassSerre/HNNIndex.lean) check both examples,
including the missing target match and the two obstructions to
matching the plane example.
