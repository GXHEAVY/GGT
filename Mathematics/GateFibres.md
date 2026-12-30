# When does a gate projection preserve every end?

**Sources.** Bürger and Kurkofka, Part III,
[preprint Lemma 3.5](https://arxiv.org/pdf/2004.00592#page=12),
give the direction bijection for contractions with finite branch sets.
Fioravanti, [proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
gives the projection rule on halfspaces. We compare the resulting
tests for a projection on vertices.

## A test on the fibres

In a connected graph suppose every vertex $x$ has a [gate](Gates.md)
$p(x)$ in a set $S$. View $p$ as a map of the ambient graph to itself.
To say that $p$ fixes an end $e$ means that for every finite deletion
$K$, some component selected by $e$ after a finite deletion $L$ maps
entirely into the component selected by $e$ after deleting $K$.

If the graph is **locally finite**, the following are equivalent.

1. Every fibre of $p$ is finite.
2. The projection fixes every graph end.

For a locally finite median graph with exact wall coordinates a third
condition is equivalent to both.

3. Every nonprincipal choice remains nonprincipal under
   [projection of its row](GateEnd.md).

This last test asks only whether all the images remain nonprincipal.
It permits distinct directions to have the same image. In the horizontal projection of the square grid, east and
northeast both project to east. North projects to the origin. Thus
the third condition fails, as do the other two. Even though the grid
has a single end, vertices arbitrarily far north return to the origin.

## Why the tests agree

**Finite fibres suffice in any connected graph.** The projection fixes
each point of $S$. A shortest path to the gate stays in the same fibre,
so each fibre is connected. Projection never increases distance.
Thus adjacent vertices map to equal or adjacent vertices. Every edge
of the induced graph on $S$ is already an edge of the source.

The [contraction theorem](Contraction.md) now applies. Choosing the
points of $S$ themselves as representatives, contraction followed by
inclusion fixes every end. There is no uniform bound on displacement
in the hypotheses.

**Conversely**, in a connected locally finite graph every infinite
vertex set approaches an end. Choose points of the set outside larger
and larger finite cuts and take an ultrafilter containing all tails.
There are finitely many components at each cut, so one component is
selected and these selections agree. If a fibre over $a$ is infinite,
its end cannot be mapped to any graph end. Just delete $a$ in the
target. This direction works for any vertex map admitting a map on
all ends.

**In a median graph**, if a fibre is infinite, take an end approached
by it. Some boundary choice over that end has every sector meeting
the fibre by the [approximation theorem](Undominated.md). Its projected
row agrees with the row of $a$ on each label and is principal.

For the reverse implication suppose a boundary choice projects to the
row of a vertex $a$. A finite list of labels isolates $a$, since one
can use the labels on the edges leaving it. All vertices agreeing
with the original choice on that list have gate $a$. Every boundary
sector is infinite, since a further finite list of tests can exclude
any prescribed finite set. Thus this fibre is infinite.

## Why the hypotheses matter

The infinite star has no ends. Deleting the centre leaves singleton
components, and none can survive all later deletions. Projection to
the centre has an infinite fibre and fixes all ends vacuously.
This explains the finite-degree hypothesis in the converse.

## Lean results

* [GateFibres](../GGT/Ends/GateFibres.lean) proves
  `Connected.end_adherent_of_infinite` and
  `Connected.finite_fibres_of_mapsEnd` in `SimpleGraph`.
  Use `IsGate.finite_contraction`, `IsGate.mapsEnd_of_finite` and
  `IsGate.mapsEnd_iff` for the vertex statements, and
  `WallDual.Boundary.gateRow_notMem_iff` for the coordinate test.
* The [tests](../GGTTest/Ends/GateFibres.lean) use
  [Mathlib's star graph](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/SimpleGraph/Star.lean)
  and the [grid directions](../GGT/Examples/GridGateEnd.lean).
