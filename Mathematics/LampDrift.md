# How do lamps on the line contribute to speed?

**Sources.** Mercier, *Conjugacy growth series of some wreath products*,
[Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
compute conjugacy length by collecting lamp products in cosets of the cursor
subgroup and minimising the walk. Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26) separate travel
from lamp adjustments in word length. We use these ideas to compute
[stable length](StableLength.md) and to study cyclic words.

Use $\mathbb Z\wr\mathbb Z$ with integer lamps on the integer line.
An element $(f,d)$ records the finitely supported configuration $f$ and the
final cursor position $d$. The letters $a^{\pm1}$ add $\pm1$ at the current
site, and $t^{\pm1}$ move one unit in either direction. A single letter
never does both. These lamps can take negative values and have no upper bound.

## What survives repetition?

For a stationary cursor, powers repeat the adjustments at the same sites.
A closed walk through those sites suffices for every positive power. The
[stationary formula](../GGT/Growth/LampPowers.lean) gives
$\tau(f,0)=\sum_i |f(i)|$. Now suppose $d\ne0$. Then

$$
\tau(f,d)=|d|+\sum_{r=0}^{|d|-1}
  \left|\sum_{i\equiv r\pmod{|d|}} f(i)\right|.
$$

For example, take $d=-2$ and lamps with values $2,-1,-3$ at $-1,1,2$.
The odd sites contribute $|2-1|=1$, the even sites contribute $|-3|=3$,
and travel contributes $2$. The speed is six. With $d=1$, values $3$ and
$-3$ at any two different sites cancel in the only residue class. The
[Lean tests](../GGTTest/Examples/LampDrift.lean) check this at sites $7$ and
$0$ together with the negative displacement example.

To see why the formula holds, write $L_i(c)$ for the lamp of value $c$ at
$i$ and $x$ for an element with displacement $d$. Conjugating $L_i(c)x$
by $L_i(c)^{-1}$ gives $xL_i(c)=L_{i+d}(c)x$. Thus one contribution can
move by any multiple of $d$ without changing stable length. Repeating on
the finite support puts all contributions in $[0,|d|)$, one signed sum per
class. This is [`exists_isConj_interval`](../GGT/Growth/LampResidue.lean).

For $d>0$ walk from $0$ to $d$, setting the lamps as they occur. In a power
the copies occupy disjoint intervals. We pay exactly the listed costs in
each copy, since any word must cover the displacement and make all required
adjustments. For $d<0$, take the inverse and translate its sites back by $d$.
This gives displacement $-d$ and negates the lamp values on the original
interval. Inversion and conjugation preserve stable length. In either case
[some conjugate attains the speed](../GGT/Growth/LampDrift.lean) as its
one-step word length.

## Which words have shortest powers?

Following Ciobanu, Hermiller, Holt and Rees,
[§1, p. 2](https://www.math.unl.edu/~shermiller2/webppr/conjugacylanguages.pdf#page=2),
call a word **cyclic geodesic** if all cyclic rotations are shortest.
A **conjugacy geodesic** is shortest among representatives of all conjugates.

For these generators the two conditions are equivalent. Moreover, if the
cursor moves by a nonzero amount, a cyclic geodesic has shortest powers.

To prove the moving case, suppose first that $d>0$. If the word moves left
at all, some rotation begins with a right move followed by a left move with
only adjustments between. After this excursion the cursor is back at zero.
The rest of the word must pass through $1$ on the way to $d$. Move the
intervening adjustments to that visit and delete both steps. The resulting
word has the same product and is shorter, a contradiction. The
[turn argument](../GGT/Growth/LampTurn.lean) works with directions reversed
when $d<0$.

Now rotate to begin with a move. For $d>0$ all adjustments occur in $[1,d]$,
and for $d<0$ they occur in $[d,-1]$. Each interval contains exactly one
representative per residue class. Shortestness rules out opposing adjustments
at a site, so the speed formula gives the full word length. Every power is then
shortest, because a shorter power would lower the speed. Every conjugate has
length at least that speed, proving conjugacy minimality. The converse follows
because every rotation represents a conjugate. For $d=0$, the
[stationary argument](../GGT/Growth/LampConjugacy.lean) uses a rotation based
at a lit lamp for a nonempty cyclic geodesic.

## A finite window test

Let $w$ have length $L$. Look at the $L$ starting positions in a period of
$w^\infty$, counting positions even if rotations coincide. The
[combined results](../GGT/Examples/LampLine.lean) give two conclusions.

- If $w$ is cyclic geodesic, its speed equals the number of shortest blocks
  of length $L+1$. Every position succeeds in the moving case. For a
  [stationary word](LampWindows.md), exactly the positions
  beginning with an adjustment succeed.
- For every word, success at all positions at length $L+1$ is equivalent to
  all powers being shortest. For the empty word there are zero positions,
  its speed is zero and every power is empty.

The extra letter matters. The [two-lamp word](../GGT/Examples/TwoLamps.lean)
$a t a t^{-1}$ passes at length four, yet only its two adjustment positions
pass at length five.

## Computing the answer from a signed word

The [calculator](../GGT/Examples/LampCalculator.lean) takes a list of signed
letters. Use `.inl ()` for $a$ and `.inr ()` for $t$, with `true` for the
positive sign and `false` for the inverse. It first computes the final
displacement $d$. A second scan stores signed lamp totals in a hash table,
keyed by the current position modulo $d$. In Lean $i\bmod 0=i$, so the
same scan gives individual lamp values for stationary words.

For nonzero $d$ sum absolute values over the $|d|$ possible keys and add
$|d|$. This gives both the stable length and the minimum length in the
conjugacy class. For $d=0$ all visited sites lie between $-L$ and $L$,
so inspecting this interval suffices. The absolute values sum to the stable
length. To obtain conjugacy length, add twice the span of the nonzero sites.
Take the span to be zero for the empty set.

Why this [span formula](../GGT/Growth/LampSpan.lean)? Stationary conjugation
translates the entire configuration. Put the leftmost lit lamp at zero and
walk to the rightmost and back. A closed tour must cover the full span in both
directions. Starting at a lit lamp minimises the travel cost, and the
adjustments cost the same after every translation.

```lean
import GGT.Examples.LampCalculator

open RestrictedWreath.LampCalculator

#eval
  let w := [(Sum.inl (), true), (Sum.inr (), true), (Sum.inl (), true), (Sum.inr (), false)]
  (drift w, speed w, conjugacyLength w, cyclic w, straight w)
```

This evaluates to `(0, 2, 4, true, false)`. The word is a cyclic geodesic,
yet two letters of travel disappear from its average cost per copy.
`cyclic` compares conjugacy length to the written length. `straight` checks
equality of speed and written length, so it rejects a nonshortest spelling
even if a different spelling of the same element has shortest powers.

The correctness theorems `speed_eq`, `conjugacyLength_isLeast`, `cyclic_iff`
and `straight_iff` apply to every signed word. The
[executable tests](../GGTTest/Examples/LampCalculator.lean) include cancellations,
empty support and a 202-letter period. The proofs verify the returned answers.
They give no runtime guarantee for hash-table operations.
