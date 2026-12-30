# Which intersection belongs to a family of cosets?

**Sources.** Mosher, Sageev and Whyte, [Lemma 2.2](https://arxiv.org/pdf/math/0405237#page=16),
show that the intersection of a finite family of subgroups
represents their coarse intersection. Abbott and Martínez-Pedroza,
[Lemmas 4.4–4.6](https://arxiv.org/pdf/2404.16628#page=15),
use conjugates to detect simplices of the coset intersection
complex and compare their infinitude under quasi-isometries of
pairs. We apply [Bowditch's embedding observation](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70)
to selected families. We do not construct the full complex here.

## Stabilizers of left cosets

Let $G$ have a finite generating family. Fix finitely many left
cosets $g_i A_i$ of arbitrary subgroups. Their
[coarse intersection](CoarseMeet.md) is represented by
$$
J=\bigcap_i g_i A_i g_i^{-1}.
$$
Each factor is the stabilizer of the corresponding coset under
left multiplication. The subgroups need not be finitely generated.

Indeed, right multiplication by $g_i^{-1}$ sends the coset onto
its stabilizer, moving each point by the word length of $g_i$.
We may therefore replace each coset by its stabilizer.
If a set is within bounded distance of two subgroups then
the [finite word ball argument](SubgroupLimit.md) puts it
within bounded distance of their intersection. Induct on the
number of subgroups. The opposite containment follows directly
from inclusion in each subgroup.

As a hand example, the even and odd integers are disjoint cosets of
$2\mathbb Z$. Their stabilizers are both $2\mathbb Z$, which
lies at finite Hausdorff distance from each coset. Intersecting
the cosets literally would lose this infinite subgroup.

## Matching cosets

Let $H$ also have a finite generating family. Suppose
$f:G\to H$ is a quasi-isometric embedding for the two word metrics,
the index set is nonempty and $f(g_i A_i)$ has finite Hausdorff
distance from $h_i B_i$ for each $i$. Write
$L=\bigcap_i h_i B_i h_i^{-1}$. Then $f(J)$ has finite Hausdorff
distance from $L$. Indeed both represent the coarse intersection
of the target cosets. This needs no matching of other cosets and
no coarse surjectivity of $f$.

In particular $J$ is infinite exactly when $L$ is infinite.
A quasi-isometric embedding has bounded fibres, which are finite
in a locally finite graph. A fixed neighbourhood of a finite
set is finite for the same reason. This recovers the
[infinitude comparison](https://arxiv.org/pdf/2404.16628#page=16)
for each matched family in the setting of Lemma 4.6.

If the target Cayley graph has uniformly [thin triangles](Hyperbolicity.md),
a [Gromov class maps](BoundaryMap.md) to one represented in $L$
exactly when it is represented in $J$. This follows by
[bounded replacement and reflection of representatives](LimitSet.md).
No quasiconvexity is needed to transport the classes of the
intersection itself. Identifying these with the common classes
of the separate subgroups is a [different assertion](InfiniteIntersection.md).

## Lean results

[CosetIntersection](../GGT/Ends/CosetIntersection.lean) proves
`Group.Generators.subgroup_coarseIntersection`,
`coset_coarselyEqual` and `coset_coarseIntersection`.
[IntersectionMap](../GGT/Ends/IntersectionMap.lean) proves
`coset_intersection_image`, `coset_intersection_infinite_iff`
and `coset_intersection_represented_iff`. The
[tests](../GGTTest/Ends/CosetTest.lean) specialise the infinitude
comparison to two matched families in one group and test an
embedding with image confined to one row of the grid.
