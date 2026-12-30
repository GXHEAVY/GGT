# Which graph ends always admit an approximation by sectors?

**Sources.** Bürger and Kurkofka, Part III,
[preprint v2, proof of Lemma 3.6, pp. 12–13](https://arxiv.org/pdf/2004.00592#page=12),
give the component tests for approach and domination.
[Stein and Zamora, Lemma 7, p. 702](https://repositorio.uchile.cl/bitstream/handle/2250/126282/FORCING%20LARGE.pdf?sequence=1#page=6)
characterise domination by finite separators. Bowditch,
[Lemma 11.12.2 and preceding discussion](https://bhbowditch.com/papers/median-algebras.pdf#page=113),
describes finite-coordinate neighbourhoods. We combine these tests in
a median graph. Our proofs use the component definition of domination
throughout and do not formalise its equivalence with disjoint paths.

## A test for a single end

For an [end](Ends.md) $e$ write $C_e(K)$ for its component after
deleting a finite vertex set $K$. A vertex $v$ **dominates** $e$ if
$v$ belongs to $C_e(K)$ for every $K$ sparing $v$. A set $A$ approaches
$e$ if it meets $C_e(K)$ for every finite $K$.

In a median graph with exact wall coordinates, fix one end $e$.
The following statements are equivalent.

* No vertex dominates $e$.
* For every vertex set $A$ approaching $e$, there is a
  [boundary choice](WallEnds.md) determining $e$ whose every
  [finite sector](CubeEnd.md) meets $A$.

The choice may depend on $A$. For instance, in the square grid the
two axes approach the same end. A direction along the horizontal axis
makes requests that the vertical axis cannot meet. See the
[projection example](GateEnd.md).

## Why absence of domination suffices

Choose $x_K$ in $A$ and $C_e(K)$ for every cut $K$. Take one ultrafilter
on the cuts containing every tail under inclusion. For each label use
the answer selected by the ultrafilter. Any finite list of answers
then holds simultaneously for some $x_K$. This gives consistency and
a point of $A$ in every finite sector.

Could the choice be the row of a vertex $v$? Pick a finite cut $K$
sparing $v$ whose selected component omits $v$. For each deleted
vertex choose one label distinguishing it from $v$. The vertices
agreeing with $v$ on this finite list form a convex set avoiding $K$.
A shortest path to $v$ stays there, so the set misses $C_e(K)$.
But all $x_L$ with $L$ containing $K$ belong to $C_e(K)$. This
contradicts the choice of answers. The limiting row is therefore
nonprincipal.

Finally, if its end differed from $e$, the two ends would select
disjoint components at some cut. A finite sector lies inside the one
selected by the limiting row. Some $x_L$ beyond this cut meets that
sector and lies in the other component, a contradiction.

## The obstruction is a neighbourhood

In **any graph**, $v$ dominates $e$ precisely when its neighbours
approach $e$. If a cut spares $v$ and a neighbour is in the chosen
component, so is $v$. For the other implication, delete $v$ as well as
the proposed cut. A vertex in the resulting selected component can
reach $v$ when $v$ is restored, by domination. Take a shortest path
in the graph with $K\setminus\{v\}$ deleted, where $K$ is the proposed
cut. Its last step comes from a neighbour in that component.

Thus no vertex of finite degree dominates an end. At any degree,
no nonprincipal choice in an exact wall map can have every finite
sector meet the neighbours of one vertex. Indeed choose a label
where the choice differs from the vertex. At most one neighbour
changes that label, since an edge changes just one label and rows
distinguish vertices. Testing that label together with each other
label forces this same neighbour to realise the whole choice.

In the [cube of finite subsets](CubeEnd.md) of the natural numbers,
every vertex dominates the unique end. Taking the empty vertex gives
exactly the singleton obstruction. The end still has many boundary
choices above it. Merely finding a choice above an end is a weaker test.

## Lean results

* [Domination](../GGT/Ends/Domination.lean) defines `DominatesEnd` and
  `ApproachesEnd` in `SimpleGraph`. Use `dominatesEnd_iff` for the
  neighbourhood test and `not_dominatesEnd` in locally finite graphs.
* [WallEnd](../GGT/Ends/WallEnd.lean) gives `separate_component`,
  `exists_adherent_iff_of_undominated`, `not_adherent_neighbors` and
  `undominated_iff` in `SimpleGraph.WallDual.Boundary`.
* The [tests](../GGTTest/Ends/Contraction.lean) use the infinite cube
  and transport absence of domination under [contraction](Contraction.md).
