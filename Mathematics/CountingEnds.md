# Can finite cuts count all the ends?

**Sources.** [Lyons and Peres, p. 242, just before Exercise 7.4](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259)
define a numerical count by finite vertex deletions. The exercise
asks about invariance. [Cameron, April 2001 draft, §9, p. 15](https://vlsicad.eecs.umich.edu/BK/SAUCY/papers/Cameron2001.pdf#page=15)
states the comparison for ray ends, identifying all infinite counts.
[Druţu and Kapovich, Definition 9.3](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
and [Exercise 9.16](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=313)
compare the count and compatible choices for compact cuts. We use
[compatible choices](Ends.md) at finite vertex cuts throughout.

For each finite set $K$ of vertices of a graph $D$, let $b(K)$
count the infinite components left after deleting $K$. Take the
supremum over all such sets, including the empty set.

**In a connected locally finite graph this supremum equals the
number of ends, with every infinite cardinality counted as infinity.**
Moreover, if there are finitely many ends, some finite set $K$ has
the following property. For every finite $L$ containing $K$, each
infinite component outside $L$ is chosen by exactly one end at
that cut.

On the integer line, $b(\varnothing)=1$ and $b(\{0\})=2$.
Deleting more vertices can leave extra finite intervals. There
are still exactly two infinite components. On a [branching tree](TreeCantor.md)
with Cantor end space, the numbers $b(K)$ are finite and unbounded.
Their supremum in the extended naturals is infinity. The much
finer conclusion of uncountability comes from the end space itself.

## Separating finitely many ends at once

Take any finite family of distinct ends. Each pair differs at
some finite cut. Form the union of those cuts. Agreement at this
larger cut would imply agreement at each smaller one by compatibility,
so all members choose distinct components. Each chosen component
is infinite. This proves the lower bound on the supremum for every
graph. The three-end case is the starting point for the
[expansion argument](EndExpansion.md), which additionally uses
finitely many vertex orbits to obtain a uniform radius.

Conversely, in a connected locally finite graph, [every infinite
component occurs](Ends.md#does-every-infinite-component-occur) as
the choice of an end. Thus $b(K)$ never exceeds the number of ends.
When the family of all ends is finite, the union construction
separates them all, even after further deletions. Surjectivity
then gives the asserted bijection.

The [infinite star](StarProduct.md) shows where this converse can
fail. Its centre has infinite degree. At the empty cut the whole
graph is one infinite component. Deleting the centre leaves only
singletons, so there is no end.

## Consequences and Lean declarations

The [quasi-isometry bijection](EndTopology.md) preserves the count
for connected locally finite graphs. This applies in particular
to changing finite generating families. The proof requires no
matching of individual cuts between the two graphs.

Lyons and Peres call this a rough isometry in
[§2.6, equation (2.20)](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=62).
For their constants $\alpha,\beta$ take $A=\max(1,\alpha)$,
$B=A\beta$ and density radius $\beta$ in our
[quasi-isometry convention](QuasiIsometry.md#what-changes-if-we-allow-bounded-errors).
Conversely, given $A,B$ and density radius $R$, take
$\alpha=A$ and $\beta=1+\max(B,R)$.

In [Ends.Number](../GGT/Ends/Number.lean) the definition
`SimpleGraph.endNumber` takes values in `ℕ∞`.

* `exists_cut_injective` and `card_end_le_endNumber` work for any graph.
* `Connected.exists_cut_bijective` assumes local finiteness and a finite
  end set. `Connected.endNumber_eq_card` uses `ENat.card` and allows
  infinitely many ends.
* `Connected.endNumber_eq_of_quasiIsometry` transfers the count.

The [tests](../GGTTest/Ends/Number.lean) check zero for finite connected
graphs, two for the line, infinity for infinite locally finite trees
of degree at least three off a finite set, the star inequality and
change of generators. These are proofs. No algorithm for computing
the supremum is asserted. The equivalences with ray classes,
end-convergent sets and geometric compact cuts are separate questions.
