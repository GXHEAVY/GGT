# How many ways are there to go to infinity?

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
discuss the line, regular trees and invariance under quasi-isometry.
We use [Mathlib's graph ends](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/SimpleGraph/Ends/Defs.lean)
and prove a bijection between sets of ends of connected locally finite graphs.

## Remembering a direction

Remove a finite set $K$ of vertices and look at the connected components
that remain. An **end** chooses a component $C(K)$ for every finite $K$.
The choices must agree as we remove more vertices. If $K\subseteq L$,
then $C(L)\subseteq C(K)$. In particular, we can never choose a finite
component, since a later cut could remove all its vertices.

An infinite simple path gives such choices. After its last visit to $K$,
the entire tail stays in one component. This construction works in any
graph. Two different paths can give the same end.

## Does every infinite component occur?

Lyons and Peres, [*Probability on Trees and Networks*, July 2013 draft, p. 264](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/lyons_peres.pdf#page=275),
count infinite components after finite cuts. For a connected locally finite
graph we can recover their one-end criterion from compatible choices.
Each cut leaves only finitely many components. If the cut is nonempty,
each component touches one of the finitely many edges incident to the cut.
An infinite component survives every larger finite cut in the sense that
some remaining component maps back to it. The finite inverse-system theorem
then gives compatible choices through that component.

Thus the graph has **one end if and only if every finite cut leaves a
unique infinite component**. In that case each chosen component has finite
complement, since the cut and all the other components form a finite union
of finite sets. See the [Lean proof](../GGT/Ends/InfiniteComponents.lean).

## The integer line has exactly two ends

The positive and negative rays choose different components after we remove
zero. Suppose a third end disagreed with the positive ray at $K$ and the
negative ray at $L$. Its component after removing $K\cup L$ would avoid
both tails and would therefore be finite. This is impossible.

The [proof](../GGT/Ends/Line.lean) applies to any geodesic line whose
vertices exhaust the graph. Surjectivity matters. An axis in a branching
tree still gives two ends, but other rays may escape along a side branch.

The [even translation action](PeriodicGraphs.md) gives a useful test.
The orbit map $n\mapsto 2n$ misses every odd vertex, and consecutive
images are two steps apart. The invariance theorem below still carries
both ends across this map.

## The square grid has one end

Woess, [§21 of *Random Walks on Infinite Graphs and Groups*](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245),
gives the Cartesian product of two infinite connected locally finite graphs
as a one-ended example. Here is a proof that works without local finiteness.

Let $K$ be any finite set of vertices of $X \mathbin{\square} Y$. Project
it to finite sets $A$ in $X$ and $B$ in $Y$. Choose $a$ outside $A$ and
$b$ outside $B$. The entire row through $(a,b)$ and the entire column
through it miss $K$. Call their component $C$.

If $x$ lies outside $A$, move from $(x,y)$ to $(x,b)$ in its column and
then to $(a,b)$ in the chosen row. The same construction starting with
a row works if $y$ lies outside $B$. Thus **every vertex outside $C$ lies
in the finite rectangle $A\times B$**. The rectangle can contain vertices
of $C$ as well.

This gives exactly one infinite component for every finite cut. Removing
more vertices can only shrink components. The infinite component for
the larger cut must therefore lie inside the unique infinite component
for the smaller one. These choices give an end and leave no room for another.

Both factors must be infinite. A line times a single vertex is still a line.

## A branching tree has uncountably many ends

Root a tree at $o$. Suppose every vertex has at least two children.
This holds in particular for locally finite trees of minimum degree three,
by the [same estimate used for expansion](Trees.md).

At each vertex, choose two children and label the choices 0 and 1.
Each infinite binary sequence now specifies a ray from $o$.
Suppose two sequences first disagree on the next step. Remove the vertex
where they make different choices. Their tails lie in disjoint branches.
A path joining the branches would contradict uniqueness of the path
in a tree. Thus distinct sequences give distinct ends.

In Lean we prove a useful intermediate fact. Two rays starting at the
same root, each at distance $n$ from it at step $n$, agree everywhere
if they represent the same end. The binary construction gives an injection
into the set of ends. It does not assert that every ray only uses the
two selected children.

The argument also works for locally finite trees of minimum degree two
when no two degree-two vertices are adjacent. Each pair of steps then
includes a choice.
Repeat each bit twice, using it at every step that offers two forward choices.
At least one step records the bit. This covers the [coset tree of a free
product of cyclic groups of orders two and three](BassSerre.md).

## Why bounded errors preserve ends

Let $f$ be a quasi-isometric embedding of connected locally finite graphs.
An edge in the source may map to a pair of vertices several steps apart.
Choose a uniform bound $r$ for that distance.

For a finite target cut $K$, remove from the source all vertices whose
images are within $r$ steps of $K$. This source cut is finite. Indeed,
the preimage of each radius-$r$ ball has bounded diameter by the reverse
distance estimate, and bounded sets in the source are finite.

Each remaining edge maps to endpoints that can be joined by a path
missing $K$. The image of the source end's chosen component therefore
lies in a single target component. These components are compatible for
different cuts because two source choices always contain a common
vertex, obtained by removing the union of the two cuts.

This gives a unique target end. Composing maps composes these assignments,
and a map moving every vertex by a bounded distance fixes every end.
A quasi-isometry has a quasi-inverse, so the induced functions on ends
are inverse bijections. For the topology of agreement on finite cuts
they are [homeomorphisms](EndTopology.md), a graph version of
[Druţu and Kapovich, Proposition 9.18](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).

For a finitely generated group the identity between word metrics for
two finite generating families is a quasi-isometry. Consequently the
rank-one lattice has two ends and a finite-rank nonabelian free group
has uncountably many ends for **every** finite generating family.

## Testing one end with subsets

Scott and Swarup, [§2 before Definition 2.3](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25),
recall the criterion using almost invariant sets. A subset $S$ of a group
is **almost invariant** if, for each $g$, only finitely many $x$ have
different membership in $S$ at $x$ and $xg$. The exceptions can depend on $g$.

For an infinite finitely generated group, having one end is equivalent
to every such subset being finite or having finite complement. On the
integer line the nonnegative half is an almost invariant subset with both
sides infinite. In the square grid no such subset exists.

- Given one end, remove the exceptions for a finite generating family.
  The membership label is constant across every edge still present, hence
  constant on the cofinite component. This works for arbitrary label values.
- Two distinct ends choose different infinite components for some cut.
  Either component gives an almost invariant subset by the
  [translated path argument](Commensurated.md#why-almost-all-vertices-stay-together).
  Both the subset and its complement are infinite.

In [`Group.OneEnded`](../GGT/Ends/OneEnded.lean) we require a finite
generating family and one end for its Cayley graph. The change of generators
theorem makes this independent of the chosen finite family. The infinitude
hypothesis in `Group.oneEnded_iff_finite_or_cofinite` matters. A finite
group has only finite subsets and has no ends.

## Direct products and lattices

For an arbitrary finite generating family of $G\times H$, project each
generator to both factors. Use those projections as separate letters,
moving in one coordinate at a time. The new Cayley graph is the Cartesian
product, and the length of $(g,h)$ is the sum of the two projected word
lengths. The end count survives the change of generators even when the
original letters move both coordinates.

When both groups are infinite this gives one end. Splitting off a coordinate
applies the result to $\mathbb Z^d$ for $d\ge 2$. Thus a group containing
a finite-index copy of $\mathbb Z^d$ has no ends at rank zero, two at rank
one, and one at higher ranks. The [tests](../GGTTest/Examples/LatticeEnds.lean)
cover the square grid, the lattice with diagonal steps, and the wallpaper
group $p4$ with its index-four translation lattice.

In Lean `Nat.card` returns zero for infinite types as well as empty ones.
The rank-zero result includes a separate emptiness proof.

## Reusing the proofs

| Question | Lean declaration |
| --- | --- |
| Why does a unique infinite component suffice? | [`SimpleGraph.card_ends_of_unique_infinite`](../GGT/Ends/Components.lean) |
| Where can the finite components lie? | [`SimpleGraph.Connected.boxProd_exterior`](../GGT/Ends/BoxProd.lean) |
| Which word lengths add? | [`Group.Generators.wordLength_prod`](../GGT/Metric/Prod.lean) |
| What if generators mix the factors? | [`Group.Generators.card_ends_prod`](../GGT/Ends/Prod.lean) |
| How does a finite-index lattice determine the count? | [`IntLattice.card_ends_of_finiteIndex`](../GGT/Examples/LatticeEnds.lean) |
| How does a ray define an end? | [`SimpleGraph.exists_end_of_ray`](../GGT/Ends/Ray.lean) |
| Does a given vertex map determine at most one target end? | [`SimpleGraph.MapsEnd.unique`](../GGT/Ends/Map.lean) |
| What does a quasi-isometry induce? | [`SimpleGraph.Connected.exists_ends_equiv`](../GGT/Ends/QuasiIsometry.lean) |
| What happens when we change generators? | [`Group.Generators.changeGenerators_ends`](../GGT/Ends/Cayley.lean) |
| How do branching choices determine ends? | [`SimpleGraph.IsTree.exists_injective_ends`](../GGT/Tree/Ends.lean) |
| Which examples use all finite generating families? | [`PeriodicLine.card_lattice_ends`](../GGT/Examples/LineEnds.lean) and [`FreeGroup.uncountable_ends_of_generators`](../GGT/FreeGroup/Ends.lean) |

The [application](../GGTTest/Tree/Ends.lean) distinguishes the rank-two free
group from the line by ends alone.

## How many ends can there be?

[Woess, §21.A, after Proposition 21.5](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246)
explains the role of isolated ends. [Behrstock, Theorem 4.8](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8)
gives the finite-cut argument for groups. We prove the following version of
the **Freudenthal–Hopf theorem**.

Let $D$ be an infinite connected locally finite graph. Suppose a group
acts by graph automorphisms with finitely many vertex orbits. Then $D$
has **one, two or uncountably many ends**. The vertex stabilisers may be
infinite. For an infinite finitely generated group, use left translation
on any Cayley graph from a finite generating family. A finite group has
no ends since we can delete the entire graph.

Why can't there be three? Suppose a finite set $S$ separates three ends.
Fix any end $e$ and any finite cut $K$. Write $C$ for the component
selected by $e$ outside $K$. We can [translate $S$](../GGT/Ends/Translate.lean)
so far into $C$ that $K$ lies in a single component outside the translate.
Indeed, put both sets inside a ball about a vertex $o$. An orbit point
$go$ lies within a uniform distance of any chosen vertex. Choose a vertex
of $C$ so far from $o$ that the translated ball lies in $C$ and misses
the original ball.

At least three components outside $gS$ are infinite. Avoid the component
containing $K$ and the one chosen by $e$. A remaining infinite component
touches $gS$ by an edge and misses $K$, so it lies inside $C$. It carries
a different end agreeing with $e$ at $K$. Thus **no finite cut isolates
an end**.

Now suppose we could list all ends. At step $n$, refine the previous
choice of component to exclude the $n$th end on the list. This is possible
because the current choice contains at least two ends. Some end satisfies
all these nested choices, contradicting the list. The
[diagonal proof](../GGT/Ends/Diagonal.lean) takes an ultrafilter limit
of the successive witnesses. At each cut there are only finitely many
components, so exactly one is selected by the ultrafilter. Choices at
different cuts agree because they arise simultaneously along the sequence.

See [`InvariantUnder.ends_trichotomy` and `Group.Generators.ends_trichotomy`](../GGT/Ends/Hopf.lean).
The [free-product example](../GGTTest/Ends/Hopf.lean) combines this with
the [splitting theorem](Splitting.md) to leave two possibilities for
nontrivial factors. The proof uses no topology on the end space.
For an infinite set Lean's `Nat.card` returns zero, so the infinite case
is expressed by `Uncountable`.
