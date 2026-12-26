# How small can the speed of a stationary period be?

**Sources.** [Mercier, equation (1) and Proposition 2.5](https://arxiv.org/pdf/1610.07868#page=6)
separates the cost of travel from that of setting the lamps. See also
[Brieussel and Gournay, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26).
[Mercier, Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9)
minimises the cost over conjugates. We use the travel argument to give a sharp
diameter bound for the speed of a periodic word.

Suppose the cursor moves in a group $Q$ with a specified generating family.
In $\mathbb Z\wr Q$, each letter either moves the cursor one step or changes
the current integer lamp by $+1$ or $-1$. The starting point is the identity,
and all lamps are initially zero. Use inverses of the cursor generators too.

## Two lamps at distance $d$

Take any shortest cursor word $U$ of length $d$. Let $a$ increase one lamp by
one. Consider the period $W=aUaU^{-1}$, where $U^{-1}$ reverses and inverts
the letters. Write $g$ for its product. The cursor returns to its starting
point, and $g^n$ adds $n$ at each end of the path. For every $n\ge 1$,

$$
|g^n|=2n+2d,\qquad L=|W|=2+2d,\qquad
\frac{\tau(g)}{L}=\frac1{1+d}.
$$

Indeed, one trip out and back suffices, with all $2n$ adjustments made during
that trip. Any word must visit the far lamp and come back. The lower bound
uses [a split at a visit](../GGT/Growth/LampVisit.lean) and the
[distance through one lit site](../GGT/Growth/LampTravel.lean).
The argument still works for $d=0$, when both adjustments are at the same site.

Starting at a lit site minimises the length among conjugates. Thus **every**
rotation is shortest. For $d>0$, the largest $k$ for which every length-$k$
block of the repeated word is shortest is exactly $L$. By the
[stationary window criterion](LampWindows.md), at length $L+1$ precisely the
two starting positions on $a$ still work. For $d=0$ all windows work.
[TwoLamps](../GGT/Examples/TwoLamps.lean) proves these formulas, including
the exact threshold in `TwoLamps.hasLocalPowers_iff`.

For example, in the fixed group $\mathbb Z\wr\mathbb Z$ with unit cursor
steps $t$, choose $U=t^2$. The period has length six. Its cube has distance
ten and the speed is two. The [tests](../GGTTest/Examples/TwoLamps.lean)
evaluate the spelling of the word and prove the distance, threshold and
speed ratio. Sending $d$ to infinity in the same group makes the speed ratio
arbitrarily small.

```lean
import GGT.Examples.TwoLamps

open RestrictedWreath RestrictedWreath.TwoLamps

example {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (generators Int.unitStep Int.unitStep).HasLocalPowers k (line d) ↔ k ≤ 2 + 2 * d :=
  line_windows hd k
```

## A bound for arbitrary support

Take a nonempty stationary period of length $L$ with every rotation shortest.
Write $S$ for its finite set of nonzero lamps, $s$ for its cardinality,
$A$ for the sum of their absolute values and $D$ for an upper bound on
all distances between sites in $S$. The [speed formula](../GGT/Growth/LampSpeed.lean)
gives $\tau(g)=A$. The [diameter bound](../GGT/Growth/LampDiameter.lean) is

$$
L\le A+sD\le A(1+D),\qquad \frac{\tau(g)}L\ge\frac1{1+D}.
$$

To see the first inequality, start at a lit site. Visit the remaining sites in
any order and return to the first site. This costs at most $sD$ moves plus
$A$ adjustments. The original word has minimal length in its conjugacy class
by [stationary cyclic geodesicity](../GGT/Growth/LampConjugacy.lean), so this
comparison works even when its own starting point is unlit. Each lit site
needs at least one adjustment, giving $s\le A$.

If $s\ge2$ and $D>0$, equality in the ratio holds exactly when

1. each nonzero lamp value is $1$ or $-1$, and
2. every distinct pair of lit sites is at distance $D$.

A pair at smaller distance can be visited consecutively, giving a strict
saving. Conversely, in a closed walk through $s$ sites at mutual distance
at least $D$, cut at a first visit to one site, then at the first visits to
the other sites in turn, and finish at the first site. Each of these $s$
legs costs at least $D$. The [separation bound](../GGT/Growth/LampSeparation.lean)
proves this also for a separated subset of the support, and
`length_eq_stableWordLength_mul_iff` gives the equivalence. For a single lit site the actual diameter
is zero and the ratio is one for any nonzero lamp value.

[Finite cursor orbits](DelayedShortcuts.md) show how much longer the test
can keep passing when one period moves the cursor.
