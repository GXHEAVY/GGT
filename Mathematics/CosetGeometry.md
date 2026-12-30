# What does a single coset match tell us about the two subgroups?

**Sources.** Martínez-Pedroza and Sánchez Saldaña,
[Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8),
deduce finite generation and quasi-isometry of matched subgroups
for a quasi-isometry of group pairs. Margolis,
[Lemma 2.7 and Proposition 2.10](https://arxiv.org/pdf/1905.03062#page=8),
compares the intrinsic geometries of coarsely embedded images.
We apply these arguments to one match under an embedding.

## Two ways to measure distance

Let $G,H$ have finite generating families and let $f:G\to H$ be a
[quasi-isometric embedding](QuasiIsometry.md) for the word metrics.
Take subgroups $A\le G$ and $B\le H$. Suppose for some $x\in G$
and $y\in H$ that $f(xA)$ and $yB$ lie at
[finite Hausdorff distance](CoarseMeet.md).

Then $A$ is finitely generated exactly when $B$ is. If so, give
each subgroup a word metric from its own finite generating family.
There is a quasi-isometry $g:A\to B$ and a constant $K$ such that
$$
d_H(f(xa),y g(a))\le K\qquad(a\in A).
$$
The displayed bound uses the ambient metric. The assertion that
$g$ is a quasi-isometry uses the intrinsic metrics. The proof gives
these for some finite generating families. The
[change of generators theorem](../GGT/Metric/WordComparison.lean)
keeps the same map for any other finite families.

For instance take the identity of the [integral Heisenberg group](Heisenberg.md)
and match any coset of its centre to itself. The intrinsic length
of $c^{r^2}$ with central generator $c$ is $r^2$. Its ambient length
is at most $4r$ for the standard horizontal generators. The intrinsic
comparison applies even though the central inclusion is distorted.

## Retaining all possible choices

Choose $K$ large enough to witness both containments. Relate $a$
to $b$ if $d_H(f(xa),yb)\le K$. Every element on either side has
a partner. For two related pairs $(a,b),(a',b')$ a finite list of
possible $a^{-1}a'$ gives a finite list of possible $b^{-1}b'$.
Indeed the first list bounds $d_G(xa,xa')$. Apply the upper
embedding estimate, add $2K$ and use finiteness of the resulting
word ball in $H$. For the reverse implication first add $2K$
and then apply the other embedding estimate.

Take a finite generating set of $A$ and add the identity.
The corresponding finite list in $B$ generates $B$. To see this,
choose partners in $A$ for $1$ and a prescribed $b\in B$.
Join those partners by generator steps and choose a partner in
$B$ at each intermediate point. A reversed step gives an inverse
of a listed element. The identity allows the prescribed endpoints
to have the same partner. Reverse the argument to transfer finite
generation in the other direction.

Now bound the intrinsic lengths of the finitely many output
differences. Following a shortest word gives a linear bound on
the output distance plus a constant for changing partners.
Apply this in both directions. Any choice of partner at each
$a$ is a quasi-isometric embedding, and every $b$ lies uniformly
close to a chosen partner by the identity step.
Compare [Cornulier and de la Harpe, Proposition 3.B.9](https://arxiv.org/pdf/1403.3796#page=74),
for the passage from coarse equivalence to quasi-isometry.

## From the subgroup to the whole group

The [one-end property](Ends.md) includes finite generation here,
so it transfers between $A$ and $B$ by the quasi-isometry of
subgroups. For a conclusion about $H$, suppose in addition that
$A$ is one-ended and [q-normal](QNormalMap.md) and that every
left coset on each side has a match on the other. Then $B$ is
q-normal as well. The [one-end theorem for q-normal subgroups](../GGT/Ends/QNormal.lean)
gives one end for $H$. Individual match bounds suffice.

In the [product example](QNormalMap.md#a-family-at-different-heights)
each height gives a match for the subgroup comparison. Using
all heights proves that $G\times K$ has one end whenever $G$
has a one-ended q-normal subgroup and both factors are finitely
generated. When $K$ is infinite, the ambient embedding is
not coarsely onto.

## Lean results

[FiniteDifferences](../GGT/Metric/FiniteDifferences.lean) proves
`Group.ControlsDifferences.fg`, `word_bound` and `isQuasiIsometry`.
[CosetGeometry](../GGT/Ends/CosetGeometry.lean) proves
`Group.Generators.fg_iff_of_coset_match`, `exists_intrinsic_quasiIsometry`,
`oneEnded_iff_of_coset_match` and `oneEnded_of_coset_matches`.
The [centre test](../GGTTest/Examples/Heisenberg.lean) checks distortion
and applies the intrinsic comparison to a self-match.
The [product tests](../GGTTest/Ends/OverlapTest.lean) check the
one-coset and all-coset conclusions separately.
