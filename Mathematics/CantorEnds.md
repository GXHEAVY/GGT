# When do the ends form a Cantor space?

**Sources.** [Druţu and Kapovich, Theorem 9.22(1), p. 295](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=315)
state the group result. For the topological step we follow
[Saúl Rodríguez, slides 4–5](https://math.osu.edu/sites/default/files/2023-06/what_is_a_cantor_space_0.pdf#page=4)
on Brouwer's characterisation. See also the Lean theorem
[`brouwer_cantorSet` in Topology by Example](https://topologybyexample.com/lean/Theorems/ExistingCharacterisations.html).
Here we prove the result directly using Mathlib's clopen sets.

**If a connected locally finite graph admits a group of automorphisms
with finitely many vertex orbits and has at least three distinct
ends, its end space is homeomorphic to the space of all infinite
binary sequences.** Consequently the ends of a finitely generated
group with infinitely many ends form a Cantor space for every finite
generating family.

For instance, the [free group](FreeGroups.md) of rank two has a
branching Cayley tree in the standard generators. The result also
applies after adding extra generators, when there can be cycles.
The integer line has [two ends](TwoEnds.md), both
[isolated](EndTopology.md#what-does-it-mean-for-two-ends-to-be-close).

## From finite cuts to perfectness

Use the [topology of agreement at finite cuts](EndTopology.md).
Write $U(e,K)$ for the ends choosing the same component as $e$
outside the finite set $K$. The space is compact. Its basic sets
are clopen, meaning open and closed, and they separate distinct ends.

The graph is countable because it is a union of finite balls about
one vertex. There are countably many finite cuts. Each cut leaves
only finitely many components. Thus even when there are uncountably
many ends, there are only countably many basic neighbourhoods.

Now use the [no-isolation argument](Ends.md#how-many-ends-can-there-be).
Translate a cut separating three ends far into the component selected
by $e$ outside $K$. This produces another end in $U(e,K)$. Every
neighbourhood of $e$ contains such a basic set, so no point is
isolated. This is perfectness of the whole space.

The orbit hypothesis matters. Join three disjoint infinite rays at
their initial vertex. Removing this vertex separates three isolated
ends. The unique vertex of degree three is fixed by every automorphism,
so vertices at different distances from it belong to different orbits.

## Why every binary sequence occurs

Consider any nonempty compact, second countable, totally separated
space with no isolated points. There are only countably many clopen
sets, since each is a finite union of members of a countable basis
by compactness. List the clopen sets as $C_0,C_1,\ldots$.

Start with the whole space. At stage $n$, in each current clopen
piece ask whether a point lies in $C_n$. If both answers occur,
this splits the piece into two nonempty clopen pieces. If everyone
would give the same answer, choose two distinct points in the piece
and a clopen set separating them. Such points exist because an open
singleton would be an isolated point. Ask the new question instead.
Either way, each resulting piece determines the answer to the original
question about $C_n$.

Each point now gives an infinite sequence of answers. Every finite
prefix fixes a clopen piece, so this map is continuous. Two points
with the same sequence belong to the same clopen sets and hence are
equal. Conversely, each infinite sequence prescribes nested nonempty
closed pieces. Compactness gives a point in all of them. This continuous
bijection from a compact space to a Hausdorff space is a homeomorphism.
The proof asserts existence and makes no canonical choice of questions.

## Lean declarations

* [CantorCoding.nonempty_homeomorph](../GGT/Topology/Cantor.lean)
  proves the general statement with `PerfectSpace` and a separate
  `Nonempty` assumption. The target is `ℕ → Bool` with the product topology.
* In [Cantor](../GGT/Ends/Cantor.lean) use
  `open scoped SimpleGraph.EndTopology`. The lemmas
  `Connected.secondCountable_ends` and `Connected.cantor_ends_of_perfect`
  need no group action. The latter assumes a nonempty perfect end space.
* `InvariantUnder.perfect_ends` and `InvariantUnder.cantor_ends`
  use the three ends and finite orbit hypothesis.
  `Group.Generators.cantor_ends` applies the result to Cayley graphs.

The [tests](../GGTTest/Ends/Cantor.lean) prove the conclusion for
every finite generating family of a free group of finite rank at
least two. They check failure of perfectness on the integer line
and use the general graph statement without an action. The three-ray
example is an illustration in the text.
