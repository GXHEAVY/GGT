# What does projection forget in a product?

**Sources.** Lyons and Peres, [Exercise 7.5](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259),
ask for one end in the Cartesian product of two infinite connected
graphs. Bowditch, [Example 11.4, p. 113](https://bhbowditch.com/papers/median-algebras.pdf#page=113),
describes product orientations for discrete median algebras. We compare
the two criteria for projection onto a slice.

## Ends see the size of the discarded factor

Let $D$ and $E$ be connected graphs, with $D$ infinite. Fix a vertex
$o$ of $E$. The map $(x,y)\mapsto(x,o)$ is a gate to the slice at $o$,
since distances add. It fixes every ambient graph end **if and only
if $E$ is finite**.

Finite $E$ gives [finite fibres](GateFibres.md). In the other direction,
when both factors are infinite the [product argument](../GGT/Ends/BoxProd.lean)
gives more than uniqueness of the end. Delete any finite set.
Outside the finite rectangle spanned by its two projections,
all vertices belong to one component. Every other component is finite.
The end must select the cofinite component, so every infinite set
approaches it. In particular, a whole column approaches it.
By the [single-fibre test](LocalGate.md), **no** vertex map depending
only on the first coordinate can take this end to any graph end.
This applies both to the first projection and to the gate into the
ambient graph.

The projection onto one rail of a two-rail ladder passes the test.
The projection of the square grid onto one axis fails it.

## Wall choices see the boundary of the discarded factor

Use two nonempty vertex sets with rows of labels $W$ and $T$.
Keep their label sets disjoint. Then every nonprincipal consistent
choice projects to a nonprincipal choice **if and only if $T$ has
no nonprincipal consistent choice**. The row calculation needs no
distance hypothesis. For exact wall coordinates on median graphs
it computes the [gate on boundary choices](GateEnd.md).

Indeed a consistent choice splits into choices $r,t$ on the two
factors. Conversely, any such pair is consistent because the
two vertices witnessing requirements in different factors can be
chosen independently. The pair is principal exactly when both
coordinates are principal. Projection sends $(r,t)$ to $(r,T(o))$.
A nonprincipal $t$ paired with any vertex row in the first factor
therefore gives a failure. If there is no such $t$, every nonprincipal
pair already has nonprincipal first coordinate.

An infinite factor may have empty boundary. The
[product with a star](StarProduct.md) then distinguishes the two tests.

## Lean results

[FactorGate](../GGT/Ends/FactorGate.lean) defines `SimpleGraph.sliceGate`.
In `SimpleGraph.Connected` use `isGate_slice`, `approachesEnd_boxProd`,
`not_mapsEnd_fst` and `sliceGate_mapsEnd_iff`. In `SimpleGraph.WallDual`
use `gateRow_slice` and `gateRow_slice_iff`. The
[tests](../GGTTest/Ends/StarProduct.lean) compare a two-point factor
with an infinite star.
