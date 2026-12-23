# Why does a free group grow so quickly?

**Source.** Clara Löh, *Geometric Group Theory*,
[Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55)
identifies the Cayley tree of a free basis.
[Example 5.1.2 and Proposition 5.1.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
give the counting argument and the comparison with other groups.
Tim Riley’s [*What is amenability?*, page 4](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=4)
uses the first letter again to rule out an invariant probability.

## Shortest words and the tree

In a free group, repeatedly cancelling adjacent inverse pairs gives a unique
reduced word. Mathlib supplies this normal form. Reduction never lengthens
a word, so the reduced length is the least possible length among all words
representing the element. The [Cayley distance](PeriodicGraphs.md) from $x$
to $y$ is therefore the reduced length of $x^{-1}y$.

Consider the graph for a free basis. Right multiplication by a letter either
appends a letter or deletes the last one. Each vertex has at most one neighbour
of equal or smaller length. A cycle would have a vertex of greatest length,
with two distinct neighbours of no greater length on the cycle. That is
impossible. The graph is connected because the basis generates, so it is a tree.

This proof works even for an infinite basis. The counting argument below
requires a finite one.

## Spheres and balls

Let $k$ be the size of a free basis. At length one there are $2k$ choices.
Delete the **first** letter of a reduced word of length $n+1$. For $n>0$,
each shorter word has exactly $2k-1$ preimages because prepending the inverse
of its first letter would cancel. This gives the sphere size
$2k(2k-1)^n$ at radius $n+1$. The ball includes the identity and all earlier
spheres, so its size is

$$
1+\sum_{n=0}^{r-1}2k(2k-1)^n.
$$

For the empty basis every ball is a singleton. For one generator the count
is $2r+1$. For two generators the first counts are as follows.

| Radius | New elements | Elements in the ball |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 4 | 5 |
| 2 | 12 | 17 |
| 3 | 36 | 53 |

The [executable checks](../GGTTest/FreeGroup/Growth.lean) enumerate the balls
independently of the formula.

## Two consequences for other groups

**An upper bound.** Any group with a generating family of size $k$ has at most
as many elements in each ball as the free group on those letters. A shortest
word lifts to a word of the same length in the free group. Relations may
identify some lifts. Splitting words also gives $v(n+m)\le v(n)v(m)$.

**An obstruction.** For $k\ge 2$ the free-basis ball contains at least $2^r$
elements. Changing finite generators preserves the failure of subexponential
growth. By [growth comparison](QuasiIsometry.md), such a free group cannot
embed quasi-isometrically into a finitely generated group of subexponential
growth. The bound $2^r$ itself was proved for the free basis.

## Can a group of slow growth contain a free subgroup?

A subgroup inclusion can shorten distances dramatically. The obstruction above
only applies if we can control that shortening. There is a second argument that
works for **every** injective homomorphism.

Write $W(a)$ for the words beginning with $a$. Left multiplication by $a$
takes every word outside $W(a^{-1})$ into $W(a)$, since no cancellation occurs.
For a left-invariant finitely additive probability $m$, this would imply

$$
1 = m(W(a^{-1})^c) + m(W(a^{-1}))
  \le m(W(a)) + m(W(a^{-1})).
$$

So the words starting with either sign of $a$ would have total mass one.
A different basis element $b$ gives another disjoint set of mass one.
The union would have mass two in a space of mass one. This argument works
even with infinitely many basis elements. Exponential growth alone would
not establish non-amenability.

[Druţu and Kapovich, Theorem 18.29(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=604)
explain how an invariant probability passes to a subgroup $H$. Pick one
representative $t$ in each orbit of $H$ acting by left multiplication. Every
element has a unique expression $ht$. Sending $ht$ to $h$ commutes with the
action, so measuring preimages gives an invariant probability on $H$.
The same proof works for any free action. In particular, an amenable group
cannot contain a nonabelian free subgroup. This applies to all finitely
generated groups of [subexponential growth](Amenability.md).

## Reusing the proofs

- [`GGT.FreeGroup.CayleyTree`](../GGT/FreeGroup/CayleyTree.lean) gives `FreeGroup.standard_wordLength`, `cayley_dist` and `isTree_mulCayley`. The cycle argument is the independent lemma `SimpleGraph.isAcyclic_of_unique_descent`.
- [`GGT.FreeGroup.Growth`](../GGT/FreeGroup/Growth.lean) gives `FreeGroup.ncard_wordSphere_succ`, `standard_wordGrowth` and `Group.Generators.wordGrowth_le_freeGroup`.
- [`GGT.FreeGroup.Obstruction`](../GGT/FreeGroup/Obstruction.lean) proves `FreeGroup.no_quasiIsometricEmbedding_of_subexponential`.
- [`GGT.Amenability.InvariantProbability`](../GGT/Amenability/InvariantProbability.lean) transports probabilities along equivariant maps, free actions and subgroup inclusions.
- [`GGT.FreeGroup.Nonamenable`](../GGT/FreeGroup/Nonamenable.lean) proves `FreeGroup.not_injective_of_amenable`. The [examples](../GGTTest/FreeGroup/Nonamenable.lean) combine it with the slow-growth theorem.
