# How much can a finite kernel change distances?

**Source.** Clara Löh, [Definition 4.4.6 and Corollary 4.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=117),
gives the group relations and the comparisons. We replace the orbit argument
for quotients with a direct estimate on shortest words.

Two groups are commensurable if they have isomorphic subgroups of finite index.
For weak commensurability we may first divide each of those subgroups by a finite
normal subgroup. The normal subgroups need only be normal in the respective
finite-index subgroups. The [Lean definitions](../GGT/Metric/Commensurability.lean)
allow the original groups to live in different universes.

## Lifting words

Let $f:G\to H$ be a surjective homomorphism with finite kernel. Choose finite
generating families for both groups. Lift each signed generator of $H$ once.
Their lengths in $G$ have a common bound $C$. A shortest word for $f(g)$ lifts
to a word for some $x$ with length at most $C|f(g)|$. Now $x^{-1}g$ belongs
to the kernel, whose elements have uniformly bounded length $R$. Thus

$$
|g| \le C |f(g)| + R.
$$

In the other direction use the maximum length of an image generator. Apply
both bounds to differences. Surjectivity gives coarse density with radius zero.
For example the projection of a direct product with a finite group onto its
first factor is a quasi-isometry. An infinite kernel would contain elements
of unbounded length, contradicting the displayed bound.

## Passing through a common quotient

Finite generation passes down to finite-index subgroups by Schreier rewriting
and up by adjoining finitely many coset representatives. It passes down to
quotients and up across finite kernels by adjoining the kernel to lifts of
generators. Thus when one weakly commensurable group is finitely generated,
so is the other. Compose the [finite-index comparisons](FiniteIndexGrowth.md),
the quotient comparisons, the isomorphism and quasi-inverses as needed.

[Importing examples](../GGTTest/Metric/Commensurability.lean) check both
finite-generation implications and show that amenability obstructs weak
commensurability. In [sheet 7, exercise 1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=220),
the same obstruction answers a different question. The cyclic groups of
orders two and three are quasi-isometric because both are finite. Taking the
free product with another cyclic group of order two gives an amenable group
in the first case and a nonamenable group in the second, by the
[free-product criterion](../GGT/BassSerre/ProductAmenability.lean).
The [checked counterexample](../GGTTest/Exercises/FreeProducts.lean) therefore
rules out preservation under free products in general.
