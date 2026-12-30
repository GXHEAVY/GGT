# Which changes of a graph preserve the topology of its ends?

**Sources.** [Kurkofka and Pitz, §2.1, preprint p. 4](https://arxiv.org/pdf/2111.12670#page=4)
give the basis of open and closed sets. Druţu and Kapovich use
[discrete component spaces in Definition 9.8 and Exercise 9.9](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=310)
and prove [Proposition 9.18 for proper geodesic spaces](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).
We prove the graph version with finite vertex cuts.

**A quasi-isometry of connected locally finite graphs induces a
homeomorphism of their end spaces.** In particular, changing the
finite generating family of a group preserves the topology on its
Cayley graph ends.

## What does it mean for two ends to be close?

An [end](Ends.md) chooses a component $e(K)$ outside every finite
vertex set $K$. If we enlarge the cut, the chosen component can only
shrink. A basic neighbourhood of $e$ consists of all ends that make
the same choice at one cut.

$$
U(e,K)=\{d : d(K)=e(K)\}.
$$

Agreement at the union of two cuts implies agreement at both.
Consequently a single cut suffices to refine any finite list of
conditions. These sets form a basis for the subspace topology on
compatible choices in the product of discrete component spaces.

Every basic neighbourhood is open and closed. An end outside it
chooses a different component at the same cut, giving a disjoint
neighbourhood. Distinct ends disagree somewhere, so the space is
Hausdorff and totally separated, hence totally disconnected. These
statements work for any graph. For example, deleting zero in the
integer line separates its two ends. Both points are isolated.

## Compactness

In a connected locally finite graph every finite cut leaves only
finitely many components. Take an ultrafilter on the ends. For each
cut exactly one component is chosen on a set belonging to the
ultrafilter. To check compatibility for two nested cuts, intersect
the two sets and take an end in the intersection. The chosen
components are therefore compatible and define an end. Every basic
neighbourhood of that end belongs to the ultrafilter. This proves
compactness, including the empty end space of a finite graph.

## Why continuity follows from the map on vertices

Suppose a vertex map $f$ induces a map $F$ on ends in the sense of
[MapsEnd](../GGT/Ends/Map.lean). For each end $e$ and each target
cut $K$ there is a source cut $L$ with $f(e(L))\subseteq F(e)(K)$.
The choice of $L$ can depend on $e$.

If $d(L)=e(L)$, apply the same condition to $d$ and $K$, obtaining
a possibly different cut $M$. Pick a vertex in $d(L\cup M)$.
Its image lies in both $F(e)(K)$ and $F(d)(K)$. As components of
the same complement they coincide. This proves continuity for every
such induced map.

A [quasi-isometric embedding](QuasiIsometry.md) between connected
graphs with locally finite source gives such a continuous map.
It may identify ends. The horizontal axis embeds isometrically
in the [square grid](Ends.md#the-square-grid-has-one-end), taking
both ends of the line to the unique grid end. A quasi-isometry
between connected locally finite graphs gives a
[bijection](../GGT/Ends/QuasiIsometry.lean), and a continuous
bijection from a compact space to a Hausdorff space is a homeomorphism.

These are the ends defined by finite vertex cuts. In graphs of
infinite valence, [directions outside balls](BallEnd.md) require
a separate comparison. We leave the relation with compact cuts of
the geometric realisation open here.

## Using the proofs

Import [EndTopology](../GGT/Ends/EndTopology.lean) and use
`open scoped SimpleGraph.EndTopology`. The scope installs the
topology on Mathlib's graph ends. The compactness argument uses
[`Connected.exists_ultrafilter_end`](../GGT/Ends/Diagonal.lean) for arbitrary
families of ends.

* `isClopen_endCylinder` and `mem_nhds_end_iff` give the basic sets.
* `Connected.compactSpace_ends` and `MapsEnd.continuous` separate
  the finiteness assumptions from the continuity argument.
* `Connected.exists_continuous_end_map` and
  `Connected.exists_ends_homeomorph` give the two map conclusions.
* `Group.Generators.changeGenerators_ends_homeomorph` uses the
  identity on group elements.

The [tests](../GGTTest/Ends/EndTopology.lean) check separation, the
empty space for a finite graph, intersection of neighbourhoods,
isolation on the line, the embedding hypotheses and the identity
for two generating families. They are proofs. The horizontal axis
illustrates the distinction in the text.
