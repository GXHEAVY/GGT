# Which height and width counts agree when cosets match?

**Source.** Abbott and Martínez-Pedroza,
[Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
[Proposition 4.9](https://arxiv.org/pdf/2404.16628#page=17) and
[Lemmas 5.4–5.6](https://arxiv.org/pdf/2404.16628#page=22),
compare infinite intersections, identify the coset intersection complexes of
reduced pairs and prove finiteness results by passing to refinements.
They use quasi-isometries of pairs. We take one subgroup on each side,
allow separate bounds for the matches and keep track of the exact indices.

## The plane already needs a correction factor

Compare the subgroup $A=2\mathbb Z\times\mathbb Z$ with the whole
plane $B=\mathbb Z^2$ by the identity of the integer plane. For the
unit steps, each column parity class is within Hausdorff distance one
of the plane. Changing the first coordinate by at most one reaches
either parity class. Both cosets of $A$ have the same infinite stabiliser,
whereas $B$ has just one coset. Thus [height and width](HeightWidth.md)
are both two on the first side and one on the second.

Let $C_A$ be the [commensurator](CoarseIndex.md) of $A$. Each class
of cosets at finite Hausdorff distance has $[C_A:A]$ members.
In the example both commensurators are the whole plane, so the
two indices are two and one. Counting each class once gives the
same answer on both sides.

## The comparison

Let $A\le G$ and $B\le H$. Give $G,H$ word metrics from finite
generating families and take a quasi-isometric embedding $f:G\to H$.
Match $xA$ with $uB$ whenever $f(xA)$ and $uB$ are at finite
Hausdorff distance. Assume **every coset on each side has a match**.
The distance bound may depend on the pair.

Assume also that $d_A=[C_A:A]$ and $d_B=[C_B:B]$ are both finite.
For every natural number $n$,
$$
\operatorname{height}_G(A)\le n d_A
\quad\Longleftrightarrow\quad
\operatorname{height}_H(B)\le n d_B.
$$
The same equivalence holds for width. Thus finite counts agree
after division by their respective indices, and an unbounded count
stays unbounded. The indices cannot simply be dropped, as the
plane example shows.

## Why it works

1. Two source cosets belong to the same class exactly when their
   stabilisers are commensurable. The [directed index comparison](CoarseIndex.md)
   preserves and reflects this relation between any two matches.
   Consequently matching induces a bijection $G/C_A\to H/C_B$.
   This step alone needs no finite index assumption.
2. Choose one lift of each member of a finite nonempty family in
   $G/C_A$ to a coset of $A$, then choose its match. By
   [finite lifting](HeightWidth.md), infinitude of the common stabiliser
   is unchanged on passage to these lifts on either side. The
   [intersection comparison](CosetIntersection.md) carries it between
   the lifted families. Hence the bijection preserves and reflects
   infinitude for the original families.
3. Test the entire family for height and every pair, including the
   diagonal, for width. The empty family has size zero. This gives
   identical bounds for the commensurators. Passing back to $A,B$
   multiplies the two counts by $d_A,d_B$ respectively.

For an **infinite** subgroup $A$, a height bound $m$ already forces
$[C_A:A]\le m$. Every finite selection of cosets in the class of
$A$ has stabilisers commensurable with $A$, so their intersection
with $A$ still has finite index in $A$ and is infinite. Selecting
$m+1$ such cosets would contradict the bound. A finite subgroup
has height zero and gives no such index estimate. See also the
[horizontal copy in a product](MatchFibres.md) for why individual
matches alone cannot transfer finiteness of the index.

## Lean

[HeightIndex](../GGT/GroupAction/HeightIndex.lean) proves
`Subgroup.HeightLE.commensurator_index`, including finiteness of
the index. In `Group.Generators`,
[HeightMap](../GGT/Ends/HeightMap.lean) proves
`exists_commensurator_coset_equiv` and
`exists_commensurator_intersection_equiv`.
[HeightComparison](../GGT/Ends/HeightComparison.lean) proves
`height_width_commensurator_iff` and `height_width_iff_of_matches`.
The [plane tests](../GGTTest/GroupAction/HeightWidth.lean) check
the index bound, the identity matches and the two equivalences for
every $n$.
