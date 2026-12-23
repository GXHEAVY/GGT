# Three ways to recognise an amenable action

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Definitions 5 and 23 and Theorems 7 and 25](https://people.tamu.edu/~grigorch/publications/zCGH.pdf)
give the Tarski alternative and Følner criterion for pseudogroups. Our
[Lean theorems](../GGT/Amenability/Foelner.lean) treat **any group acting
on a set**. No assumptions on stabilisers, generators, countability or
the number of orbits are required.

For a left action of $G$ on $X$ the following are equivalent.

1. There is a $G$-invariant finitely additive probability on all subsets of $X$.
2. For every finite $K\subseteq G$ and every integer $k\geq 1$, some
   finite nonempty $S\subseteq X$ satisfies
   $$ k |KS\setminus S| < |S|. $$
3. There is no bijection from two copies of $X$ to $X$ given piecewise
   by finitely many group elements.

In (2), $KS$ is the union of the translates $gS$ for $g\in K$.
Testing tolerances $1/k$ suffices because they can be made arbitrarily
small. We use the external boundary. If both directions of a move are
wanted, include the element and its inverse in $K$. In (3), each point
on each copy can choose its own move from the same finite list. See the
[formal definitions](../GGT/Amenability/Paradoxical.lean).

## Why the tests agree

An invariant probability gives equal mass to a set and its image under
an injective piecewise translation. Partition the domain into finitely
many pieces according to the move and add their masses. A bijection as
in (3) would give two disjoint images of mass one.

If (2) fails, there are $K$ and $k$ such that adding the translates by
$K$ always increases size by at least a fraction $1/k$. Keep the old
points by allowing the identity move. After $k$ steps each finite set
has at least twice as many available destinations. All the moves are
drawn from $(K\cup\{1\})^k$, still finite. The
[matching theorem](../GGT/Combinatorics/Matching.lean) used for
[graph doubling](Doubling.md) produces the forbidden bijection.

Finally suppose (2) holds. For $g\in K$, the two differences of $gS$
and $S$ have equal size, so their symmetric difference has size at most
$2|KS\setminus S|$. Choose one witness for every pair $(K,k)$, ordered
by inclusion and increasing precision. Every fixed $g$ eventually lies
in all the tested sets of moves. The symmetric difference ratio tends
to zero, giving a Følner net for counting measure. Mathlib's
[`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Group/FoelnerFilter.lean)
then gives (1). The construction uses choice and provides no search
algorithm for the sets.

## Examples

[Integer translations](Amenability.md) admit an invariant probability,
so small-boundary sets exist for every finite set of shifts. For the
rank-two free group acting on itself, nonamenability instead gives a
paradoxical decomposition. If the same group acts with a fixed point,
that singleton witnesses (2). Even the empty set is covered by the
statement. It admits no probability, and matching two empty copies to
one takes no moves. The [checks](../GGTTest/Amenability/Foelner.lean)
exercise all four cases.
