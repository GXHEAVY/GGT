# Which contractions preserve the ends of a graph?

**Source.** Bürger and Kurkofka, *Duality theorems for stars and combs
III*, [preprint v2, p. 8](https://arxiv.org/pdf/2004.00592#page=8)
and [Lemmas 3.5–3.6, pp. 12–13](https://arxiv.org/pdf/2004.00592#page=12),
give the direction bijection and the tests for closure and domination.
We use their directions, namely compatible component choices, as
[Mathlib graph ends](Ends.md). The result here is a bijection of
sets with specified behaviour on components. We do not put a topology
on the end spaces.

## The hypotheses

Suppose a map $f$ from the vertices of $G$ to the vertices of $H$
partitions $G$ into **finite nonempty connected sets**, one fibre per
vertex of $H$. Distinct vertices of $H$ are adjacent exactly when an
edge of $G$ joins their fibres. No common size bound is required.
The graphs may be disconnected and vertices may have infinite degree.

For example, partition a ray into successive blocks of lengths
$1,2,3,\ldots$. Each block contracts to one vertex of another ray.
Inside a single fibre the distances can be arbitrarily large as the
block varies. The theorem places no bound on these distances.

## Two maps on ends

A vertex map carries $e$ to $d$ when, for each finite target cut,
the image of some selected source component lies in the selected target
component. This condition, `MapsEnd`, determines the target end uniquely.

* **Forward.** For a finite cut in $H$, remove its entire preimage
  in $G$. Each remaining edge maps to a point or an edge outside
  the cut. Thus the image of a component lies in one component.
* **Backward.** Choose one representative in each fibre. For a cut
  in $G$ remove its image in $H$. Two surviving adjacent vertices have
  an edge between their fibres. Their representatives can be joined
  using that edge and paths within the two fibres. The entire route
  avoids the original cut.

In each direction nested cuts give compatible components because
the two selected source components have a common vertex. Going from
$H$ to $G$ and back fixes every vertex. Going from $G$ to $H$ and back
moves vertices within their own fibres. Enlarge a proposed cut to the
union of the fibres it meets. Outside that finite enlargement the move
stays in one component of the original complement. Thus the induced
functions on ends are inverse, independently of the representatives.

## What happens to a set or a dominating vertex?

Write $d$ for the image of $e$. A set $A$ meets every component selected
by $e$ exactly when $f(A)$ meets every component selected by $d$.
The forward direction follows immediately from the component condition.
For the converse use the backward map, also excluding the images of
the original cut vertices. Then one can move from the representative
to the actual point of $A$ inside its fibre without hitting the cut.

A vertex $u$ [dominates](Undominated.md) $d$ precisely when **some fixed
vertex** in its fibre dominates $e$. Take the union of the neighbourhoods
of that fibre. Its image consists of all neighbours of $u$ and possibly
$u$ itself, which can always be deleted. For a finite union meeting
every selected component, some one member meets every selected component.
Otherwise take the union of the finitely many cuts witnessing failure.
Apply this to the neighbourhoods and use the domination test.

The [gate application](GateFibres.md) checks the branch set hypotheses
using shortest paths.

## Lean results

* [Contraction](../GGT/Ends/Contraction.lean) defines
  `SimpleGraph.IsFiniteContraction`. Use `ends_equiv`,
  `adherent_iff`, `dominatesEnd_iff_exists` and `dominated_iff`
  in that namespace. The [tests](../GGTTest/Ends/Contraction.lean)
  transport the undominated condition across the bijection.
* [Domination](../GGT/Ends/Domination.lean) proves
  `SimpleGraph.approachesEnd_iUnion_iff`. The ray partition above
  illustrates the hypotheses and is not an executable test.
