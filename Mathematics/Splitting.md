# Splitting over a finite group gives more than one end

**Source.** Danny Calegari, *Combinatorial Foundations*,
[Theorem 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7)
states Stallings' theorem. We prove the direction from a splitting to
multiple ends, using the [almost invariant subset criterion](Ends.md#testing-one-end-with-subsets).

## Which splittings?

For every finite generating family, the Cayley graph has at least two
distinct ends in each of the following situations.

- $A *_C B$ with $C$ finite and both attaching maps injective with proper
  image. This includes all free products of two nontrivial groups.
- An HNN extension along an isomorphism of finite subgroups. No properness
  assumption is needed here. Even the extension of the trivial group
  has a stable letter acting by translation.

Neither statement requires finite vertex groups or a locally finite tree.
In particular the [examples](../GGTTest/BassSerre/Splitting.lean) include
two copies of $C_2\times\mathbb Z$ amalgamated over their common involution.
If an attaching map of an amalgam is onto, the amalgam reduces to the
opposite factor and this conclusion need not hold.

## Cutting along an axis

Consider a group acting on a tree with finite pointwise stabilisers of
edges. Suppose an element $t$ translates a geodesic line $l$ by $m>0$
steps. Cut the edge from $x=l(0)$ to $y=l(1)$. Colour a group element
$g$ according to whether $gx$ is closer to $y$ or to $x$.

Both colours occur infinitely often. Positive powers of $t$ give the
first colour and negative powers give the second. The line is geodesic,
so the orbit points with different coordinates are distinct.

Now fix $k$ and choose a walk from $x$ to $kx$. If $g$ and $gk$ have
different colours, the translate of the walk by $g$ must cross the cut
edge. For each directed step of the walk and each orientation of the
cut edge, the elements sending that step to that edge form an empty
set or a coset of the stabiliser of the step. Thus there are only
finitely many exceptions for each $k$. Either colour is a nontrivial
almost invariant subset.

In the [amalgam](BassSerre.md) the translating element is a product of
two elements outside the common subgroup, one from each side. In an
[HNN extension](HNN.md) the stable letter supplies the translation.
The edge stabilisers are conjugates of the finite edge group in both cases.

## Reusing the proofs

- [`SimpleGraph.IsTree.crossing_edgeSide`](../GGT/Tree/EdgeSide.lean)
  identifies the unique crossing edge using the four-point inequality.
- [`SimpleGraph.TranslatesLine.nontrivial_ends`](../GGT/Tree/Splitting.lean)
  takes an action, a line translation and finite stabilisers of adjacent
  ordered pairs. Other elements may invert edges.
- [`BassSerre.Amalgam.nontrivial_ends`, `BassSerre.FreeProduct.nontrivial_ends`
  and `BassSerre.HNN.nontrivial_ends`](../GGT/BassSerre/Splitting.lean)
  give `Nontrivial` for the type of ends. This means at least two and
  includes infinite end spaces.

The converse construction of a splitting from a group with several ends
is outside this proof.

## Exact counts

[Löh, Definition 8.2.13 and Theorem 8.2.14](https://www.math.uni.wroc.pl/~swiatkow/_dydaktyka/ggt/ggt_book_draft_clara_loh.pdf#page=278)
specifies the index conditions for infinitely many ends. We obtain the
following counts for the splittings above, always assuming that the
resulting group has a finite generating family.

| Splitting over a finite group | Exactly two ends | Uncountably many ends |
| --- | --- | --- |
| Amalgam with both maps proper and injective | Both images have index two | At least one index differs from two |
| Free product of nontrivial groups | Both groups have order two | At least one group has order different from two |
| HNN extension | Both associated subgroups equal the base | At least one is proper |

The [trichotomy](Ends.md#how-many-ends-can-there-be) leaves just these
two columns once we know the group has several ends. A [two-ended
group](TwoEnds.md) has a cyclic subgroup of finite index, so it is
[amenable](../GGT/Amenability/Ends.lean). Apply the
[amalgam criterion](AmalgamAmenability.md) or the [HNN criterion](HNNAmenability.md).
For a proper amalgam, amenability forces both indices to be two. In the
HNN case at least one associated subgroup must be the whole base. Both
are finite of equal order so the other must also be the whole base.

In every case in the middle column the vertex groups are finite and
the earlier Bass–Serre line argument gives two ends. The last column
includes infinite indices. For example, the common involution has
infinite index in each copy of $C_2\times\mathbb Z$, so the amalgam
has uncountably many ends. In Lean an infinite subgroup index is
recorded as zero. The [proofs](../GGT/BassSerre/FiniteEdge.lean) use
`index ≠ 2` under the properness hypothesis to include this case.
See the [examples](../GGTTest/BassSerre/FiniteEdge.lean) for all three rows.
