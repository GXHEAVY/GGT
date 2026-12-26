# Does growth depend on the generators?

**Source.** Clara Löh, [*Geometric Group Theory*, Proposition 4.2.5(1)](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101),
compares the word metrics from two finite generating sets of a group. We prove the
word length inequalities and apply them to [Schreier balls](SchreierBalls.md)
in an arbitrary left action.

## What changes on the integer line?

Start at zero. With the generator $1$ and its inverse, the points reachable in at
most $r$ moves form the interval $[-r,r]$. Allow a step of size two as well.
Now we can reach every integer in $[-2r,2r]$ by taking double steps and, if
necessary, one final single step. No move covers more than two units.

| Generators (inverses allowed) | Points at radius 3 or less | Count at radius $r$ or less |
| --- | --- | --- |
| $\{1\}$ | $-3,\ldots,3$ | $2r+1$ |
| $\{1,2\}$ | $-6,\ldots,6$ | $4r+1$ |

The counts differ at every positive radius. Both grow linearly. What can we
say about a generating family for which we have no counting formula?

## Comparing the balls

Fix a group $G$ acting on $X$ and two finite generating families $P,Q$ of $G$.
Write $B_P(x,r)$ for the points reachable from $x$ in at most $r$ moves using
$P$ and inverses. Express each generator of $P$ as a word in $Q$ and vice versa.
Choose a positive integer $C$ at least as large as all these word lengths.
Inverting a word costs the same number of letters. Replacing every letter of
a word of length at most $r$ therefore gives a word of length at most $Cr$
representing the same group element. In particular,

$$
B_P(x,r)\subseteq B_Q(x,Cr),\qquad B_Q(x,r)\subseteq B_P(x,Cr).
$$

The same $C$ works for every centre. The proof makes no assumption about
stabilisers or transitivity. It compares the two families at the same point.
Different orbits of one action can have different growth.

## Comparing spaces

[Löh, Proposition 4.2.5 and Definition 4.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
use the estimates on word lengths to compare metrics. Apply them to the element
$x^{-1}y$. The identity is bi-Lipschitz between the two word metrics. Composing
with it changes the constants and keeps every input and output of the original
map. This works in either direction, including when the other space has no
group structure. A chosen quasi-inverse still works because bounded distances
remain bounded.

[WordComparison](../GGT/Metric/WordComparison.lean) defines comparisons using
some finite generating families. A family of size $n$ can be indexed by
$\mathrm{Fin}\,n$, including the empty family for the trivial group. The
comparison lemmas allow any finite index types. Without finiteness even the
integer line can collapse to diameter one by taking all integers as generators.

[Löh, §4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=128)
asks which assignments to finitely generated groups survive quasi-isometry.
[GroupInvariant](../GGT/Metric/GroupInvariant.lean) fixes a universe of groups
and a common type of values. For a property, preservation in one direction
suffices because a quasi-inverse gives the reverse implication. For instance,
[an amenable group and a nonamenable group](../GGTTest/Metric/WordComparison.lean)
cannot be quasi-isometric. Equal values alone give no converse, since a constant
assignment is also invariant.

## Why subexponential growth survives

Suppose $|B_P(x,n)|<b^n$ eventually for every real $b>1$. Given $c>1$,
choose $b>1$ close enough to one that $b^C<c$. For all sufficiently large $r$,

$$
|B_Q(x,r)|\le |B_P(x,Cr)|< b^{Cr}=(b^C)^r\le c^r.
$$

Exchanging the families gives the converse. Thus one can check the growth
hypothesis of the [amenability theorem](Amenability.md) with whichever finite
generating family makes counting easiest. For the group itself, use the
action by left multiplication at the identity.

## Reusing the proofs

| Question | Lean declaration |
| --- | --- |
| How does a homomorphism affect word length? | [`Group.Generators.wordLength_map_le`](../GGT/Growth/WordLength.lean) |
| How do the balls compare? | [`Group.Generators.exists_schreierBall_comparison`](../GGT/Growth/ChangeGenerators.lean) |
| What happens when we rescale the radius? | [`HasSubexponentialGrowth.comp_mul`](../GGT/Growth/Subexponential.lean) |
| Can I change generators in an action? | [`Group.Generators.subexponential_schreierBall_iff`](../GGT/Growth/ChangeGenerators.lean) |
| What about the group itself? | [`Group.Generators.subexponential_wordBall_iff`](../GGT/Growth/ChangeGenerators.lean) |

The [integer example](../GGT/Growth/Integers.lean) proves both counts for all
radii. The proof of `Int.subexponential_schreierBall` uses only the first count
to cover **every** finite generating family of the integers.
