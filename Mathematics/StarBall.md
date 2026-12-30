# How many ball directions can lie above one end?

**Source.** Krön, [Example 5, Figures 5a and 5d](https://arxiv.org/pdf/math/0010033#page=12),
compares the complete graph and a line of cliques. We test
[components outside balls](BallEnd.md) on the complete graph
and on products with an infinite star.

All three graphs below have just one [vertex end](Ends.md).

| Graph | Ball directions above the end |
| --- | ---: |
| Countably infinite complete graph | 0 |
| Integer line times an infinite star | 2 |
| Square grid times an infinite star | 1 |

**Complete graph.** Every finite deletion leaves an infinite
connected graph. Deleting the closed ball of radius one about
any vertex leaves nothing. The comparison map misses the vertex end.

**Products.** The two factors are infinite and connected, so the
[rectangle argument](FactorGate.md) gives a unique vertex end.
Projection to the first factor is a [quasi-isometry](StarProduct.md).
It follows that the product has as many ball directions as the first
factor. For a locally finite first factor we can count its vertex
ends instead. This gives two for the integer line and one for the grid.
In both products the vertex end is dominated by every star centre.

Thus the comparison can identify distinct directions, and it can
also be bijective even though the end fails the
[bounded displacement test](BallEscape.md). On the line product,
projection onto the centres fixes both ball directions. It still
fails to fix the single vertex end.

## Lean results

In [StarBall](../GGT/Examples/StarBall.lean), use
`StarProduct.no_ballEnds_complete`, `complete_one_end` and
`complete_not_surjective` for the clique. For products use
`star_equiv`, `star_card`, `ballEnds_star`, `star_not_injective`, `star_slice`
and `grid_star_unique`. The [tests](../GGTTest/Ends/BallEnd.lean)
compare the two actions on the line product and check failure of
escape on the grid product.
