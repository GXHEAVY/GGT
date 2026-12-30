# How many wall labels can differ in one Gromov class?

**Sources.** Oyakawa, [Lemma 5.3, pp. 21–22](https://arxiv.org/pdf/2509.04613v2#page=21),
bounds the Roller distance in a fibre by a hyperbolicity parameter
controlling both initial segments and products
([Definition 2.31, p. 9](https://arxiv.org/pdf/2509.04613v2#page=9)).
Beyrer and Fioravanti, [Corollary 3.12, p. 24](https://arxiv.org/pdf/1810.08087#page=24),
give a quotient homeomorphism under their standing assumptions of
finite dimension and local finiteness. Here we bound the number of
differing labels using a vertex thin-triangle constant.

## Equality of classes

In a median graph with exact wall coordinates and
[$C$-thin triangles](Hyperbolicity.md), two nonprincipal choices
have the same [Gromov class](WallClass.md) exactly when they differ
on finitely many labels. In that case they differ on at most $C$.
This identifies the set of classes with the quotient by finite
difference. We do not equip either set with a topology.

The forward bound comes from a detour through a [gate](Gates.md).
Suppose $b,d$ have equal images and let $F$ be any finite set
of disagreements. Choose a vertex $p$ in the sector agreeing with
$b$ on $F$. Let $q$ be its gate to the sector agreeing with $d$
on $F$.

Choose samples for $b,d$ that also agree with their respective
choices on $F$. By [the direct product test](ProductBoundary.md)
their mixed products tend jointly to infinity. Changing the
basepoint to $p$ changes products by at most the distance between
basepoints. Take late terms $x,y$ in the two sectors with

$$
(x|y)_p>d(p,q)+C.
$$

The gate $q$ lies on a shortest path from $p$ to $y$. Thinness
places it within $C$ of a shortest path from $p$ to $x$, since
every point on the opposite side from $x$ to $y$ lies too far
from $p$. Thus

$$
2|F|\le d(p,q)+d(q,x)-d(p,x)\le 2C.
$$

The lower bound counts the labels on which $p$ and $x$ both
differ from $q$. This holds for every finite set of disagreements,
so there are at most $C$ in total. The reverse implication already
holds without hyperbolicity by the common-label argument.

## Two tests

* In the [square grid](GateEnd.md), the east and northeast
  choices agree on infinitely many forward horizontal labels and
  differ on infinitely many vertical ones. They map to the same
  class. The finite-difference conclusion fails here.
* On the [line times an infinite star](StarBall.md), take the
  forward line choice and any vertex of the star. The choices are
  distinct as the vertex varies. They differ on only finitely many
  star labels, so the fibre is infinite. The graph inherits thin
  triangles from the line by quasi-isometry. A bound on the number
  of disagreements does not bound the number of choices in a fibre.

## Lean results

[WallFibre](../GGT/Ends/WallFibre.lean) proves
`SimpleGraph.WallDual.Boundary.card_le_of_toGromov_eq`,
`toGromov_eq_iff` and `ncard_le_of_toGromov_eq`.
The [tests](../GGTTest/Ends/WallBoundaryTest.lean) check the grid
and the infinite star fibre and apply the quantitative bound.
