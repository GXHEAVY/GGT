# How many cosets can one coset match?

**Sources.** Abbott and Martínez-Pedroza,
[Proposition 3.4](https://arxiv.org/pdf/2404.16628#page=10)
and [Definition 3.8, Theorem 3.9 and Lemma 3.12](https://arxiv.org/pdf/2404.16628#page=11),
prove invariance of reducibility for quasi-isometries of pairs.
Their induced maps have uniformly finite fibres. Compare Hughes,
Martínez-Pedroza and Sánchez Saldaña,
[Lemma 6.11](https://samhughesmaths.github.io/Preprints/2021SHEMPLJSS.pdf#page=21),
for an earlier implication assuming a reduced target. We take a
single subgroup on each side and allow a quasi-isometric embedding
with a separate distance bound for each match.

## A class of cosets

Let $A$ be a subgroup of a group $G$. Its commensurator $C_A$ consists
of those $g$ for which $gAg^{-1}$ is commensurable with $A$. For
one subgroup the pair is called **reducible** if $[C_A:A]$ is finite.
This asks how much larger $C_A$ is than $A$. The
[commensuration test](CoarseIndex.md) asks whether $C_A=G$.

The class of $xA$ consists of the left cosets whose stabilisers
are commensurable with $xAx^{-1}$. Its members are exactly $xcA$
with $c\in C_A$. Thus $cA\mapsto xcA$ gives a bijection from the
coset space $C_A/A$ to this class. No normality is required.
For a word metric on $G$ from a finite generating family, this is
also the class of cosets at finite Hausdorff distance from $xA$.

## Choosing matches

Take $A\le G$, $B\le H$ and a quasi-isometric embedding $f:G\to H$
for word metrics from finite generating families. Select any
relation matching $xA$ to $uB$ only when $f(xA)$ and $uB$ lie at
finite Hausdorff distance. A partner is a **distinct coset**.
The relation in Lean may select specific representatives. One pair
of representatives suffices to match two cosets, and repeated
matches of those same two cosets count once.

Suppose $[C_A:A]$ is finite and every target coset has a selected
partner. Then the following are equivalent.

1. $[C_B:B]$ is finite.
2. Each source coset has finitely many selected partners.
3. For each $a\in G$ there is a ball about $f(a)$ meeting every
   selected partner of $aA$. The radius may depend on $a$.

Indeed, for any two selected matches, their source cosets lie in
the same class exactly when their target cosets do, by the
[comparison of stabilisers](CoarseIndex.md). So all partners of
one source coset lie in one target class, if there are any.
Conversely choose a match for $B$. Every member of its class has
a partner in the corresponding source class. That class is finite.
If each of its members has finitely many partners, their union is
finite and contains the whole class of $B$. Finally, finitely many
partners can be met by one ball, and a finite ball meets only
finitely many disjoint cosets.

The reverse transfer assumes $[C_B:B]$ finite and coverage of every
source coset. Now $[C_A:A]$ is finite exactly when each target coset
has finitely many partners. Equivalently, for each $b\in H$, a ball
about $b$ meets the **images** of all selected partners of $bB$.
The preimage of a finite ball is finite by the lower distance
inequality and finiteness of word balls in $G$.

## Why the individual matches alone do not suffice

Use the [horizontal inclusion](QNormalMap.md) $G\to G\times K$,
$x\mapsto(x,1)$ with product generators. Match $xA$ to
$(x,k)(A\times\{1\})$ for every $k\in K$. The Hausdorff distance
is the word length of $k$. Every pair of points incurs this cost
in the second coordinate, and keeping the first coordinate unchanged
attains it by the product word-length formula. The
[intrinsic geometry](CosetGeometry.md)
of the two subgroups agrees, and every coset on either side has
a partner.

For $A=G$ and $K$ infinite the source has one coset. It has a
different partner at every height. The target subgroup is normal,
so its commensurator is the whole product and its index there is
infinite. This lies outside the published theorem. Neither a common
distance bound nor coarse surjectivity holds.

## Lean

[CosetMultiplicity](../GGT/Ends/CosetMultiplicity.lean) defines
`Subgroup.commensurableCosetsEquiv` and `Subgroup.cosetPartners`
and proves `finiteRelIndex_of_finite_cosetPartners`.
[MatchFibres](../GGT/Ends/MatchFibres.lean) proves
`Group.Generators.coarselyEqual_cosets_iff`,
`target_index_iff_finite_partners`, `source_index_iff_finite_partners`,
`target_index_iff_image_bound` and `source_index_iff_coset_bound`.
The [product tests](../GGTTest/Ends/OverlapTest.lean) prove the
more general statement that $A\times\{1\}$ has finite index in its
commensurator exactly when $A$ does and $K$ is finite.
