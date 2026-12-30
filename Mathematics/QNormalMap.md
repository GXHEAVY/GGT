# Can matching cosets preserve q-normality?

**Sources.** Peterson and Thom, [§5.1, pp. 578–579](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18),
give the generating condition and restrict it to infinite subgroups.
Uschold, [Lemmas 4.1 and 5.1, pp. 1096–1097](https://ems.press/content/serial-article-files/51229#page=8),
constructs connected graphs on cosets and on conjugates. Abbott and
Martínez-Pedroza, [Theorem 1.4(1)](https://arxiv.org/pdf/2404.16628#page=3)
and [Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
give the homotopy equivalence of coset intersection complexes
and the infinitude comparison for quasi-isometries of pairs.
We work directly with chains of representatives.

## Which chains connect the group?

Call $A\le G$ **q-normal** if $A$ is infinite and the elements $t$
for which $A\cap tAt^{-1}$ is infinite generate $G$.
Take group elements $x,y$ as representatives of the two left
cosets $xA,yA$. Allow a step between them when
$$
xAx^{-1}\cap yAy^{-1}\ \text{is infinite}.
$$
This asks about the stabilizers of the cosets. Changing either
representative leaves the test unchanged. We allow the cosets
to coincide. This differs from Uschold's first graph, which uses
edges from chosen generators in a finitely generated group, and
his second, in which distinct
cosets may already give the same conjugate. See also his
[Appendix A, p. 1101](https://ems.press/content/serial-article-files/51229#page=13)
for connectivity of the second graph.

The subgroup is q-normal exactly when any $x,y$ are joined by a
chain of **at least one** such step. Indeed conjugation by $x^{-1}$
shows a step is allowed exactly when $x^{-1}y$ satisfies the
generating test. Thus the steps from $1$ to $g$ yield a product
expression for $g$. Even one step implies $A$ is infinite.
Conversely use a word for $x^{-1}y$ and follow it starting at $x$.
Steps can be reversed, and a repeated representative gives a step
when $A$ is infinite. Requiring a nonempty chain excludes the
trivial finite group even though a single vertex is connected.

## Which matches are enough?

Take finite generating families for $G,H$ and a
[quasi-isometric embedding](QuasiIsometry.md) $f:G\to H$.
Fix $A\le G$, $B\le H$. Match $x$ with $u$ when $f(xA)$ is at
[finite Hausdorff distance](CoarseMeet.md) from $uB$.
Suppose every representative on each side has a match on the
other. Then $A$ is q-normal in $G$ exactly when $B$ is q-normal in $H$.

Indeed for two matches the [intersection comparison](CosetIntersection.md)
preserves and reflects the step condition. Given any endpoints
in $H$, pick matches in $G$, join these by a chain, and choose
a match of each intermediate representative. This gives a chain
in $H$ with the prescribed endpoints, even if some vertices
collapse. Reverse the roles for the converse.

For quasi-isometries of pairs with one infinite subgroup on each
side this also follows from preservation of connectivity in
Theorem 1.4. Compare the uniform bound in
[Definition 2.4](https://arxiv.org/pdf/2404.16628#page=7).
Here the bounds can depend on individual matches. We use neither
hyperbolicity nor coarse surjectivity of the ambient map.

## A family at different heights

Choose finite generating families for $G$ and $K$.
Embed $G$ as $G\times\{1\}$ in $G\times K$ with the
[product generating family](../GGT/Metric/Prod.lean). The coset
$xA$ matches $(x,k)(A\times\{1\})$ for every $k$. The word lengths
in the two factors add, so a bound is the length of $k$. With
$K$ infinite these lengths are unbounded, and the point $(1,k)$
is at least this far from the entire image. Consequently the
individual bounds cannot be made uniform.

For the application to [one-ended groups](HNN.md), one also
needs the target subgroup itself to be one-ended. See
[`Group.OneEnded.of_qNormal`](../GGT/Ends/QNormal.lean). The integer line is q-normal
in itself and has two ends. The [criterion using all conjugates](Commensurated.md)
has separate hypotheses.

## Lean results

[OverlapChain](../GGT/Ends/OverlapChain.lean) proves
`Subgroup.isQNormal_iff_chains` and `IsQNormal.transfer`.
[QNormalMap](../GGT/Ends/QNormalMap.lean) proves
`Group.Generators.overlap_iff_of_matches` and
`qNormal_iff_of_matches`. The [product tests](../GGTTest/Ends/OverlapTest.lean)
check the matches at every height and the lack of a uniform bound
when the second factor is infinite.
