# Why can an amenable group grow exponentially?

[*Amenability 2*, Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1)
asks for two generators, exponential growth and amenability of the lamplighter
group. The [finite subgroup criterion](FiniteSubgroups.md) gives a fourth
test, and the [linear growth classification](LinearGrowth.md) gives its ends.

## Positions and lamps

A group element records a position on the integer line and a set of lit lamps.
Initially the position is zero and all lamps are off. Right multiplication by
the switch toggles the current lamp. A step moves the position by one, leaving
the lamps as they are. A word can switch only finitely many lamps. Conversely
we can visit each lit site, switch once and finish at the requested position.

The [construction](../GGT/GroupAction/RestrictedWreath.lean) works with lamps
taking values in a group D and positions in a group Q. It uses the subgroup
of [Mathlib's regular wreath product](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/RegularWreathProduct.lean)
whose lamp function differs from the identity at finitely many sites.
Multiplication of (f,q) by (g,p) gives (h,qp) with h(i) = f(i)g(q⁻¹i).
Conjugating an origin switch by a move to q switches the lamp at q.
Generating families for the factors thus give a generating family for
the restricted wreath product. For the [lamplighter](../GGT/Examples/Lamplighter.lean)
both families have one member.

## Count choices along a path

Walk n steps to the right. At each site before moving, either switch or skip.
The two choices can be read back from the corresponding lamp because the path
never returns. This gives at least 2ⁿ different elements in the radius-2n ball.
The [general argument](../GGT/Growth/RestrictedWreath.lean) uses a shortest
path of length n in any infinite finitely generated position group, with any
nontrivial finitely generated lamp group. Changing finite generators preserves
the failure of subexponential growth.

## Build an invariant probability

The position map is a homomorphism onto Q. Any finite collection in its kernel
uses only finitely many sites between them. On those sites we have a finite
direct product of copies of D. The [local and extension criteria](Extensions.md)
therefore give amenability if both factors are amenable. Each factor embeds,
so the [converse](../GGT/Amenability/RestrictedWreath.lean) also holds.

For two-state lamps on the line the factors are finite cyclic and infinite
cyclic. This infinite amenable group has at most two ends. Two ends would
force linear growth, so it has one.

## Why bounding torsion orders is insufficient

A torsion element must have zero displacement, since the integer line is
torsion-free. Then its square switches each lamp an even number of times.
Fix a set $S$ of $n$ sites. The elements with **cursor at zero** and all
lamps outside $S$ off form a subgroup. Multiplication adds the lamp states
at each site modulo two, so this subgroup is a product of $n$ copies of
$C_2$ and has order $2^n$. See [`mem_sites_iff` and `card_sites`](../GGT/GroupAction/LampSites.lean).
Allowing arbitrary cursor positions would give infinitely many elements
even with every lamp off. The unbounded orders of these finite subgroups
rule out word hyperbolicity.
The [Lean examples](../GGTTest/Examples/Lamplighter.lean) use ten sites and
check the general restriction on element orders.

## Exact word length

[Cleary and Taback, Proposition 3.2](https://arxiv.org/pdf/math/0309344#page=5)
give the length for the switch and unit move. Let S be the finite set of
lit lamps and p the final cursor. Let a and b be the minimum and maximum
of S together with 0 and p. The [length formula](../GGT/Examples/LampLength.lean) is

    length = |S| + 2(b − a) − |p|.

Every word needs at least one switch for each lit lamp. To bound the
walk, enclose every visited position in an interval. A step can enlarge the
interval only when it moves away from zero. Thus twice the span minus
the current displacement can increase by at most one per move.
For equality, walk to one endpoint, traverse the interval switching each
required lamp once, then walk to p. Choose the order that finishes the
traversal closer to p. The Lean proof clears the lamps in reverse.

For instance, with lamps at −2 and 3 and cursor at 1 we pay for two
switches and nine moves. Starting left gives the route 0, −2, 3, 1.
[`cost` runs on finite sets](../GGTTest/Examples/LampLength.lean), including
the empty set and cursor positions beyond both lit extremes.
`wordLength_eq` connects that computation to the word metric. Reading the
lit set from an abstract group element uses a noncomputable choice of finite
support.

## How far is the first exit?

[Cleary and Taback, Theorem 4.3 and Figure 2](https://arxiv.org/pdf/math/0309344#page=10)
use a configuration with all lamps in [−n,n] on and cursor at zero.
Following [Riley, p. 36](https://pi.math.cornell.edu/~riley/Teaching/Solvable_groups/The_Geometry_of_Solvable_Groups-Amin_Saied.pdf#page=39),
[`HasEscapeDepth`](../GGT/Metric/DeadEnd.lean) counts the shortest path to
the exterior of the closed ball, including the escaping step. The largest
radius about the starting configuration still contained in the ball is one
less. For n ≥ 1 the configuration is a dead end.

The starting length is 6n+1. In this two-state case the [exact escape
distance](../GGT/Examples/LampDepth.lean) is **2n+1**. Here is the lower
bound. Consider a further word of length at most 2n. Taken on its own,
let it have k lit sites, span w and final position p. Then

    k + 2w − |p| ≤ 2n.

If w ≤ n, its required sites are all within [−n,n], so neither the lamp
count nor the span can increase. Otherwise the resulting span is at most
w+n, since the two intervals both contain zero and the second has width
greater than n. The lit count increases by at most k. The new length is
therefore at most

    (2n+1) + k + 2(w+n) − |p| ≤ 6n+1.

For equality in the escape distance, walk 2n+1 steps to the right. The new
length is 6n+2. This also corrects one step in the cited preprint's proof
on p. 10. A more distant lit lamp is unnecessary for escape. The cursor
can leave the interval while all lamps stay unchanged. The conclusion of
unbounded depth holds. The [test for Figure 2](../GGTTest/Examples/LampDepth.lean)
checks starting length 31 and first exit after 11 steps.
