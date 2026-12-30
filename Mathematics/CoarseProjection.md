# Can arbitrary nearest choices detect a boundary class?

**Sources.** Dey and Kapovich, [§2.5, Lemma 2.6 and Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=10),
relate accumulation in the limit set of a quasiconvex subset of a
hyperbolic group to unbounded projection. They fix a nearest map, require all geodesics between
points of the subset to stay close to it and allow arbitrary input
sequences. We require one suitable shortest path per pair. Here the input is a Gromov sequence, degrees may be
infinite and a fixed projection error is allowed. We use the
[detour estimate](Quasiconvex.md) inspired by Gouëzel,
[§10, p. 66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=66).
The example uses Löh's [Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55)
on the free Cayley tree.

## Three equivalent tests

In a connected graph with $C$-thin triangles fix a basepoint $o$,
a [Gromov sequence](ProductBoundary.md) $r$ and a nonempty
$Q$-quasiconvex subset $S$. For each $i$ choose $v_i\in S$
within additive error $A$ of minimising distance from $r_i$.
The following are equivalent.

* The class of $r$ has a Gromov representative entirely in $S$.
* The numbers $d(o,v_i)$ are unbounded.
* The sequence $v$ is Gromov.

When these hold, $v$ has the same class as $r$ and escapes every
ball. The criterion is independent of all the choices, even if we
choose afresh on a repeat visit. For the two rails of the
[triangle example](Quasiconvex.md), move along the third rail
from $(0,2)$ through $(i,2)$ and switch between the two nearest
rails in any order. The result always represents the original class.
The [grid example](GateSequence.md) shows why thin triangles matter.

## From late terms to the whole sequence

Put $B=2(A+Q+2C)+1$. Apply the detour bound to $r_i,v_i,y$
for $y\in S$. The triangle inequality gives
$$
2(r_i|y)_o\le 2d(o,v_i)+B.
$$
Taking $y$ late in a representative in $S$ forces all sufficiently
late projections outside any prescribed ball. Here equality of
classes implies joint product divergence by hyperbolicity.

Conversely use the detour bound with $y=v_0$. Then
$$
2(r_i|v_i)_o\ge 2d(o,v_i)-2d(o,v_0)-B.
$$
If projections are unbounded, choose indices $f(j)\ge j$ at
which the right hand side tends to infinity. The product
inequality through $r_{f(j)}$ gives joint divergence between
$r$ and $v\circ f$. Thus $v\circ f$ is a Gromov representative
in $S$. The first estimate now forces escape along the entire
sequence. Reapplying the second estimate with $f(j)=j$ proves
the full assertion. Any Gromov sequence escapes by its diagonal
product test.

## When the choice matters

In the [free Cayley tree](FreeGroups.md) on
$a,b$ take $r_n=a^n$ and $S=\{a^k b^k:k\ge 0\}$. The signed
exponent sum sending $a$ to one and $b$ to minus one changes by
one on an edge. It vanishes on $S$, so every point of $S$ is at
least $n$ from $r_n$. Both the identity and $a^n b^n$ attain
that distance. The latter has distance $2n$ from the identity,
as seen by counting both letters positively. Its product with
$r_n$ at the identity is $n$. The tips thus represent the
class, while the constant choice of the identity misses it.
The distance between the two minimisers rules out any fixed
quasiconvexity constant by the diameter bound.

## Lean results

[CoarseProjection](../GGT/Ends/CoarseProjection.lean) proves
`IsGromovSequence.shares_of_diagonal`,
`IsQuasiconvex.represented_iff_unbounded`, `projected_iff` and
`shares_of_represented`. See the [rail](../GGTTest/Ends/ProjectionTest.lean)
and [tree](../GGTTest/Ends/TipTest.lean) proofs. The
[image comparison](LimitSet.md) transports the first test through
a quasi-isometric embedding.
