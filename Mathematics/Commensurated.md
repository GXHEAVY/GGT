# One end from a subgroup

**Source.** Conner and Mihalik,
[Proposition 4.1, pp. 3516–3517](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=8)
and [Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=3).
We prove the conclusion about ends. The paper also studies semistability
and simple connectivity at infinity, which we do not address.

## The criterion

Let $H$ be a finitely generated subgroup of infinite index in $G$.
Suppose $H\cap gHg^{-1}$ is infinite for every $g\in G$. Then the Cayley
graph of $G$ has **one end**. In particular this applies to an infinite
**commensurated** subgroup with the stated generation and index conditions.
Commensuration means that the intersection has finite index in each of the
two groups. An infinite group has no finite subgroup of finite index.

The paper takes $G$ finitely generated and includes generators for $H$ in
its generating set. Our proof works for every generating family of $G$,
even an infinite one. In that case the assertion concerns
[graph ends defined by finite vertex cuts](Ends.md) for that family.
We use no invariance theorem for changing infinite families.

## Why almost all vertices stay together

Remove a finite set $K$ from the Cayley graph. Label each remaining vertex by
its component and give the deleted vertices a separate label. Fix $g\in G$.
A path from the identity to $g$ translates to a path from $x$ to $xg$.
Only finitely many $x$ make this path hit $K$, because each path vertex
can be sent to each point of $K$ by just one left translation. Thus
$f(xg)=f(x)$ for all but finitely many $x$.

This property suffices for any label function $f$. The exceptional set
may depend on $g$.

1. **Most cosets have a constant label.** Take the union of the finite
   exceptional sets for generators of $H$. On any left coset missing that
   union, each generator preserves the label, as does its inverse. Only
   finitely many cosets can fail this test.
2. **All constant cosets agree.** Compare $xH$ and $yH$ with $y=xg$.
   Choose $k\in H\cap gHg^{-1}$ avoiding the finitely many exceptions for
   $f(xkg)=f(xk)$. Now $xk$ belongs to the first coset and
   $xkg=y(g^{-1}kg)$ to the second.
3. **Almost every vertex gets that label.** If there are $n$ exceptional
   cosets, choose representatives $t_i$ of $n+1$ distinct cosets. For each
   $x$, the cosets $xt_iH$ are distinct, so at least one is good. Outside
   a finite set of $x$, all the equalities $f(xt_i)=f(x)$ hold at once.

Consequently one component contains all but finitely many vertices.
The [unique infinite component criterion](../GGT/Ends/Components.lean)
gives exactly one end.

## From a graph action to a subgroup

[Le Boudec and Wesolek, Introduction, p. 3](https://adrienleboudec.perso.math.cnrs.fr/commens.aaut.pdf#page=3)
observe that an action on a connected locally finite graph has commensurated
vertex stabilisers. Indeed $G_x$ moves $y$ only within the finite sphere
of radius $d(x,y)$ about $x$. Orbit–stabiliser gives finite index of
$G_x\cap G_y$ in $G_x$. Exchange $x$ and $y$ for the other index.

In particular, a single infinite orbit with an infinite finitely generated
stabiliser suffices. Orbit–stabiliser gives the infinite index, and the
sphere argument gives commensuration. No assumption on the number of
other orbits is needed.

For an [HNN extension](HNN.md) with both associated subgroups of finite
index, the tree is locally finite. The stable letter's axis contains
infinitely many vertices in the orbit of the base vertex. Thus the base
is commensurated and has infinite index in the extension. If the base is
infinite and finitely generated the criterion applies.

For example, $BS(2,3)$ has one end although its tree has uncountably many.
The requirement that the stabiliser be infinite matters. Over the trivial
base the HNN extension has two ends.

## Reusing the proofs

| Question | Lean declaration |
| --- | --- |
| When is a label constant outside a finite set? | [`Subgroup.FG.eventually_constant_of_infinite_intersections`](../GGT/Ends/AlmostInvariant.lean) |
| Are infinite intersections enough? | [`Group.Generators.card_ends_of_infinite_intersections`](../GGT/Ends/Commensurated.lean) |
| What if the subgroup is commensurated? | [`Group.Generators.card_ends_of_commensurated`](../GGT/Ends/Commensurated.lean) |
| How does an action supply commensuration? | [`SimpleGraph.InvariantUnder.commensurator_stabilizer`](../GGT/GroupAction/Commensurated.lean) |
| When does one orbit suffice? | [`SimpleGraph.InvariantUnder.one_end`](../GGT/Ends/Commensurated.lean) |
| When does an amalgam have one end? | [`BassSerre.Amalgam.one_end`](../GGT/BassSerre/Ends.lean) |
| How many ends does the extension have? | [`BassSerre.HNN.one_end`](../GGT/BassSerre/HNNEnds.lean) |
| Which signed exponents are covered? | [`BaumslagSolitar.one_end`](../GGT/Examples/BaumslagSolitar.lean) and [tests](../GGTTest/Examples/BaumslagSolitar.lean) |
