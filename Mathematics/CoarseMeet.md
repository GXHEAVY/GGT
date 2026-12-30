# Which subsets have a coarse intersection?

**Sources.** Bowditch, [§15, pp. 68–69](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70),
defines binary coarse intersection by stabilisation and states
that quasi-isometric embeddings preserve it. Abbott and
Martínez-Pedroza, [§2, pp. 7–8](https://arxiv.org/pdf/2404.16628#page=7),
use finite Hausdorff distance to match subsets. We work with
graph vertices and formulate intersection as a greatest lower
bound.

## Containment with a distance allowance

Work in a connected graph. Write $X\preceq Y$ if every point
of $X$ is within a fixed distance of some point of $Y$. Write
$X\sim Y$ if both containments hold, equivalently if the Hausdorff
distance is finite. By the triangle inequality the relation
$\preceq$ is transitive. This gives Bowditch's order on classes
in the vertex metric. If $X\preceq Y$ then some closed vertex
neighbourhood of $Y$ contains $X$ and represents the same class
as $Y$. Conversely inclusion of representatives implies coarse
containment by transitivity.

For a family $(F_i)$ call $S$ a **coarse intersection** if for
every set $X$ we have
$$
X\preceq S\quad\Longleftrightarrow\quad
X\preceq F_i\ \text{for every }i.
$$
The bound on the right can depend on $i$. Taking $X=S$ gives the
lower bound property, and testing two answers against each other
gives uniqueness up to $\sim$.

For finite families this is equivalent to
$S\sim\bigcap_i N_s(F_i)$ for all sufficiently large $s$, using
closed vertex neighbourhoods. Indeed, choose a common bound $r$
for the distances from $S$ to the $F_i$. Every intersection of
neighbourhoods of radius $s\ge r$ contains $S$ and is coarsely
contained in $S$ by the defining property. Conversely any common
lower bound lies in one such intersection by taking a maximum,
so it is coarsely contained in $S$. Also $S$ itself is a lower
bound by comparison with a single such intersection.

## Why embeddings suffice

Let $f:D\to E$ be a [quasi-isometric embedding](QuasiIsometry.md)
between connected graphs. Its two distance bounds give
$X\preceq Y$ exactly when $f(X)\preceq f(Y)$.
Suppose the family is nonempty, $S$ is a coarse intersection
of the $F_i$, and $f(F_i)\sim G_i$ individually. Then $f(S)$
is a coarse intersection of the $G_i$, even for an infinite
family with this order definition.

Indeed $f(S)$ is a lower bound. Given any lower bound $Y$ in
the target, fix one index. Its match gives a radius $R$ such
that every point of $Y$ is within $R$ of an image point.
Let $X$ consist of all vertices whose images are within $R$
of some point of $Y$. Then $Y\sim f(X)$. Reflection of containment
shows $X\preceq F_i$ for each $i$, hence $X\preceq S$. This
gives $Y\preceq f(S)$ as required.

## Example and limits

Embed the integer line as the horizontal axis of the
[axial grid](Gates.md). Match two copies of the whole
line to the rows of heights zero and one. The rows are disjoint.
Their coarse intersection is represented by the horizontal
axis. For the empty family the whole space is a coarse intersection.
Its image here fails that test because points of increasing height
are arbitrarily far from the axis. This explains the nonempty
hypothesis without requiring coarse density.

## Lean results

[CoarseContainment](../GGT/Ends/CoarseContainment.lean) defines
`SimpleGraph.CoarselyContained` and `CoarselyEqual`.
[CoarseMeet](../GGT/Ends/CoarseMeet.lean) defines
`IsCoarseIntersection` and proves `isCoarseIntersection_iff`,
`IsCoarseIntersection.image` and `unique`. See the
[grid proofs](../GGTTest/Ends/CosetTest.lean) and the
[application to cosets](CosetIntersection.md).
