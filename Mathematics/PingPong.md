# How can two shears generate a free group?

[Löh, Theorem 3.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=81)
gives the ping-pong criterion and
[Example 3.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=84)
gives the two matrices and the argument on the real plane. We work on integer
vectors and use Mathlib's free product theorem.

## Which coordinate is larger?

Consider the maps $a(x,y)=(x+2y,y)$ and $b(x,y)=(x,y+2x)$ in
$\mathrm{SL}_2(\mathbb Z)$. Let $A$ consist of vectors with $|x|>|y|$ and
$B$ of those with $|y|>|x|$. The coordinate vectors witness nonemptiness.
The two diagonals belong to neither domain.

For $(x,y)\in B$ and any nonzero integer $n$,

$$
|x+2ny|\ge 2|n||y|-|x|\ge 2|y|-|x|>|y|.
$$

Thus $a^n$ sends $B$ into $A$. This includes $n=1$ and $n=-1$ since
$|n|\ge 1$ suffices. Interchanging coordinates gives $b^n A\subseteq B$.
For instance $a^{-1}$ sends $(1,2)$ to $(-3,2)$.

## Why does this rule out relations?

Group a reduced word into alternating nonzero powers. If the first and
last powers are powers of $a$, the word sends $B$ into $A$ and cannot
act trivially. The same argument works with the roles reversed. If the
word starts with $a^n$ and ends with a power of $b$, conjugate it to
$a^k w a^{-k}$, choosing $k$ different from $0$ and $-n$. The new word
starts and ends with powers of $a$. Conjugation preserves triviality.

The [Lean criterion](../GGT/FreeGroup/PingPong.lean)
`FreeGroup.injective_lift_of_ping_pong_zpow` uses the decomposition of
a free group as a free product of infinite cyclic groups. It allows any
family of at least two generators and requires pairwise disjoint nonempty
domains. Löh's two-domain theorem only requires that $B$ have a point
outside $A$. We prove injectivity into the ambient group without assuming
the family generates it.

## What follows for the whole group?

In [the application](../GGT/Examples/IntegralShears.lean),
`Matrix.SpecialLinearGroup.shearPair_injective` works for any two distinct
coordinates in a finite index type. In dimension two the [free subgroup
obstruction](FreeGroups.md) gives `sl2Int_not_hasInvariantProbability`.
This conclusion needs no claim about the index of the free subgroup.

The [importing examples](../GGTTest/Examples/IntegralShears.lean) recover
the free pair and rule out subexponential growth for any finite generating
family of the ambient group.
