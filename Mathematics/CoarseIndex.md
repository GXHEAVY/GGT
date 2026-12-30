# Which cosets must match to preserve commensuration?

**Sources.** Mosher, Sageev and Whyte,
[Corollary 2.4, p. 17](https://arxiv.org/pdf/math/0405237#page=17),
identify coarse containment of subgroups with finite relative index.
Conner and Mihalik,
[Corollary 2.4, p. 6](https://cdn.vanderbilt.edu/t2-my/my-prd/wp-content/uploads/sites/3054/2019/01/Commensurated2.pdf#page=6),
characterise membership in the commensurator using finite Hausdorff
distance. Compare Abbott and Martínez-Pedroza,
[Lemma 3.7](https://arxiv.org/pdf/2404.16628#page=11), for two subgroups.

Conner and Mihalik's [earlier Corollary 5](https://arxiv.org/pdf/0912.5357#page=5)
calls commensurated subgroups *quasi-normal*. Here
[q-normality](QNormalMap.md) requires that the subgroup be infinite
and that the elements conjugating it to a subgroup meeting it in
an infinite subgroup generate the ambient group.

## Reading an index from a word metric

Let $G$ have a finite generating family and let $A,B$ be any subgroups.
Write $A\preceq B$ if $A$ lies in a bounded neighbourhood of $B$. Then
$$
A\preceq B \quad\Longleftrightarrow\quad [A:A\cap B]<\infty.
$$
For instance a coordinate axis in the integer plane lies in the plane,
but the plane contains points arbitrarily far from the axis. The order
of the subgroups matters.

Suppose $A\preceq B$. The [coarse intersection estimate](CosetIntersection.md)
gives $A\preceq A\cap B$. For each $x\in A$ choose $y\in A\cap B$
within that bound of $x^{-1}$. Then $xy$ represents $x(A\cap B)$
and belongs to a fixed finite word ball. Conversely, from finitely many
representatives take one $r$ of $x^{-1}(A\cap B)$. Now $xr$ belongs to
$A\cap B$ and has distance at most the maximum representative length
from $x$.

The two containments together say precisely that $A$ and $B$ are
commensurable. Since $gA$ and $gAg^{-1}$ are at finite Hausdorff distance
by right translation, $gA$ is at finite Hausdorff distance from $A$
exactly when $g$ belongs to the commensurator of $A$. This holds for
every $g$ exactly when $A$ is [commensurated](Commensurated.md).

## Two matches give a directed comparison

Let $f:G\to H$ be a quasi-isometric embedding between groups with finite
generating families. Take $A\le G$ and $B\le H$. Suppose $f(xA)$ is at
finite Hausdorff distance from $uB$, and $f(yA)$ from $vB$. The two
bounds may differ. Put $A_x=xAx^{-1}$ and $B_u=uBu^{-1}$, and likewise
for $y,v$. Then
$$
[A_x:A_x\cap A_y]<\infty
\quad\Longleftrightarrow\quad
[B_u:B_u\cap B_v]<\infty.
$$
Indeed $A_x\preceq A_y$ is equivalent to $xA\preceq yA$.
The two metric inequalities for $f$ preserve and reflect
[coarse containment](CoarseMeet.md). Replace the images by their
matches and the matches by their stabilisers. Reversing the ordered
pair gives the other index test.

Thus if $A$ is commensurated, it suffices that **every target coset**
have a match to conclude that $B$ is commensurated. Any two target
cosets then have commensurable stabilisers. Conversely if $B$ is
commensurated, covering the source cosets suffices for $A$. Each match
still requires both distance bounds. The [plane inclusion](HNNIndex.md)
shows why source coverage alone can fail to transfer commensuration
to the target.

## Lean

In `Group.Generators`,
[CoarseIndex](../GGT/Ends/CoarseIndex.lean) proves
`coarselyContained_iff_finiteRelIndex`, `coarselyEqual_iff_commensurable`
and `coarselyEqual_coset_iff`. The expression `B.IsFiniteRelIndex A`
measures the index in **A**.
[CommensuratorMap](../GGT/Ends/CommensuratorMap.lean) proves
`finiteRelIndex_iff_of_matches`, `commensurable_iff_of_matches`,
`commensurator_eq_top_of_target_matches`,
`commensurator_eq_top_of_source_matches` and
`commensurator_eq_top_iff_of_matches`.
