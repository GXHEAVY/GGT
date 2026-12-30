# Can a median graph have a ball direction but no wall boundary?

**Source.** Bandelt and van de Vel,
[§2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
give the [simplex graph](Simplex.md) construction. We apply it
to a chain of overlapping cliques on the natural numbers.

**Yes.** Join distinct natural numbers $i$ and $j$ when
$i\le 2j+1$ and $j\le 2i+1$. Each vertex $i$ has finitely many
neighbours because they all lie below or at $2i+1$. Hence the
base graph has no infinite clique. Its simplex graph is median
and has no nonprincipal choice of membership sides.

## Escaping every ball

In the simplex graph use the empty clique as basepoint.
Distance from it is the size of the clique. For each $n$ take
the clique $A_n=[n,2n+1]$ of size $n+2$. Its overlap with
$A_{n+1}$ is $[n+1,2n+1]$ of size $n+1$.

| $n$ | $A_n$ | Common labels with $A_{n+1}$ |
| --- | --- | --- |
| 0 | $\{0,1\}$ | $\{1\}$ |
| 1 | $\{1,2,3\}$ | $\{2,3\}$ |
| 2 | $\{2,3,4,5\}$ | $\{3,4,5\}$ |

A shortest path between consecutive cliques keeps all their common
labels. Losing a common label and restoring it would require two
extra changes. Thus every vertex on the path is outside the closed
ball of radius $n$.

Select the component of $A_n$ outside that ball. It contains
$A_{n+1}$ by the path argument, so the next component is contained
in it. The selections therefore form a [ball direction](BallEnd.md).
No wall choice gives it. In particular, by the
[geodesic criterion](Visible.md), there is no geodesic ray from
the empty clique representing this direction. The obstruction
concerns shortest paths. The growing overlaps still allow travel
outside successively larger balls.

## Lean results

[CliqueChain](../GGT/Examples/CliqueChain.lean) defines `base`, `level`
and `direction`. Theorems `interval_far` and `step` justify nesting.
Use `empty_boundary` and `not_surjective` for the failure of the
[wall comparison](WallBall.md). The [tests](../GGTTest/Ends/WallBall.lean)
exclude a geodesic representative and show that some vertex dominates
the underlying end. The table illustrates the general formulas.
