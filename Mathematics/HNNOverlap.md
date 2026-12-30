# Can the base cosets detect an infinite edge group?

**Sources.** Yang, [§4.4, Theorem 4.10, pp. 24–25](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5),
describes the HNN tree and its stabilisers. Combine this with
the intersection argument of Martínez-Pedroza and Wise,
[Lemma 2.2](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5).
For the metric comparison we use the idea of Abbott and Martínez-Pedroza,
[Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
comparing infinitude of intersections for quasi-isometries of pairs.

## A test inside one extension

Let $\varphi:A\to B$ be an isomorphism of subgroups of $G$.
Write $E$ for the [HNN extension](HNN.md) with
$tat^{-1}=\varphi(a)$ for $a\in A$. Identify $G$ with its image.
Then
$$
G\text{ is q-normal in }E \quad\Longleftrightarrow\quad A\text{ is infinite}.
$$

If $A$ is infinite then $G$ is infinite. Each element of $G$,
and also the stable letter $t$, conjugates $G$ to a subgroup
meeting $G$ in an infinite subgroup. For $t$ the intersection
contains $B$. These elements generate $E$.

If $A$ is finite, the edge from $gG$ to $gtG$ has stabiliser
$gBg^{-1}$, which is finite. The base fixes the vertex $G$.
If the base were q-normal, the [fixed point argument](VertexStabilizers.md)
would force $t$ to fix it too. But $tG$ is a different vertex.
This argument needs no finite generation or hypothesis on ends.

If $G$ has [one end](Ends.md), then $E$ has one end exactly when
$A$ is infinite. In the infinite case use the one-ended q-normal
subgroup theorem. In the finite case the [splitting theorem](Splitting.md)
gives at least two ends for any finite generating family of $E$.
One end for $G$ includes finite generation, and adjoining $t$
then generates $E$.

## Comparing two extensions

Equip two HNN extensions with word metrics from finite generating
families. Let $f$ be a quasi-isometric embedding from the first
to the second. Match a left coset of the first base to one of the
second when its image under $f$ is at finite Hausdorff distance
from that coset. Assume each coset on each side has a match.
The bound can depend on the pair.

Then the edge group of the first is infinite exactly when the
edge group of the second is. Indeed [q-normality passes both ways](QNormalMap.md).
If the first base has one end, so does the second by
[a single match](CosetGeometry.md). In that case the two extensions
also agree on whether they have one end. We never assume a common
bound for all matches or that $f$ has coarsely dense image.

For example take $G=\mathbb Z^2$ twice, identifying the trivial
subgroup with itself in one case and the whole plane with itself
in the other. Both bases have one end. Only the second extension
has one end. No such embedding with matches covering both families
can go from the first to the second.

## Lean

In `BassSerre.HNN`, [HNNOverlap](../GGT/BassSerre/HNNOverlap.lean)
proves `isQNormal_base_iff`, `oneEnded_iff_of_base`,
`infinite_iff_of_base_matches` and `oneEnded_iff_of_base_matches`.
It uses [finite_adj_stabilizer](../GGT/BassSerre/Splitting.lean)
and [the infinite case](../GGT/BassSerre/HNNOneEnd.lean).
The [plane tests](../GGTTest/BassSerre/HNNOverlap.lean) check both
extremes and the obstruction to matching.
