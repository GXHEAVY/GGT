# Do sectors and ends see the same approximations?

**Sources.** Bowditch,
[Example 11.5 and Lemma 11.12.2, p. 113](https://bhbowditch.com/papers/median-algebras.pdf#page=113),
describes the boundary of a cube and finite tests for approach.
Chen, Poulin, Tao and Tserunyan,
[§2.G](https://arxiv.org/pdf/2308.13010v2#page=18), compare compactifications
when hyperplanes are finite. We apply the
[halfspace test recalled after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10)
by Bandelt, Chepoi and Eppstein to an arbitrary nonempty starting set.

## Finite tests for a boundary choice

Fix a median graph with [exact wall coordinates](MedianTest.md).
Each boundary choice selects one side per label. Every pair of selected
sides intersects but no vertex lies on all of them. A **sector** asks
for agreement on just a finite set of labels.

For a nonempty starting set $S$, the following are equivalent.

* Each pair of selected sides, including repetitions, meets $S$
  simultaneously.
* Each sector meets the [median closure](MedianClosure.md) of $S$.

Indeed each side is convex. The [round bound](MedianDepth.md) gives
a witness for any finite set of requests. Round $k$ handles up to $m_k$
labels, where $m_0=2$ and $m_{k+1}=m_k+\lfloor m_k/2\rfloor$. This
increases by at least one each time. Conversely, in a sector testing two sides, any
generated witness must descend from a starting vertex on both sides.
Here the complement of each side is also convex.

For any finite deletion the [associated end](WallEnds.md) selects a
component containing an entire sector. So every selected component meets
the closure. This implication needs no local finiteness.

## How the cube separates the two questions

In the [cube of finite subsets](MedianDepth.md) of an infinite label set,
every subset describes a consistent choice. Ask for presence on the
subset and absence elsewhere. Two requests can always be met by taking
just the requested positive labels. Precisely the infinite subsets give
boundary choices, as in Bowditch's example.

Starting with all vertices of size at most two, a sector is reachable
at round $k$ exactly when it asks for at most $m_k$ **positive** labels.
Take just those labels. Conversely every representative must contain
them all. Thus every boundary choice admits approximation on each finite
set of labels, and each defeats every fixed round.

Yet the graph has **one end**. Delete any finite set of vertices. Given
two surviving vertices, choose a label unused by either or by any deleted
vertex. Add it to both. The halfspace containing that label misses the
deletion and contains a shortest path between the enlarged vertices.
Remove the extra label at the other end of the path. This connects all
survivors. The all-positive choice supplies an end.

Now start with singleton vertices alone. After every finite deletion a
fresh singleton survives, so even this set meets every selected component.
All its vertices are just one step from the empty set. For any boundary
choice pick two distinct positive labels. No singleton contains both,
so even the median closure misses that sector. This graph has infinite
degree. The example separates finite deletions from finite coordinate
tests and makes no assertion about escape from finite-radius balls in
locally finite graphs.

## Lean results

* [SectorDepth](../GGT/Ends/SectorDepth.lean) proves
  `Boundary.sector_round`, `pairWitnesses_iff` and `meets_component`
  in `SimpleGraph.WallDual`. In `FiniteSupportCube` use
  `boundaryEquiv`, `depth_iff` and `no_uniform_round`.
* [CubeEnd](../GGT/Ends/CubeEnd.lean) gives `mem_component`, `one_end`,
  `singleton_in_component` and `misses_some_sector`. The
  [tests](../GGTTest/Ends/SectorDepth.lean) include the all-positive
  choice on the natural numbers, a sector with no requested labels and
  the pair zero and one. For labels zero through four with only three and four
  required present, the pair $\{3,4\}$ already works in round zero.
