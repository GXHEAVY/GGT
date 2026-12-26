# Can one extra letter reveal stable length?

**Sources.** Brieussel and Gournay,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26) separate the
cost of lamp settings from the cost of visiting their support. That section
takes both groups infinite and the lamp group without dead ends.
[Mercier, Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9) minimises
over conjugates using cursor cosets. We use direct word arguments to test
cyclic rotations and count successful extensions.

Take a restricted wreath product $A\wr Q$, writing the lamp group $A$ first.
Each site of the cursor group $Q$ carries a lamp. Only finitely many values
differ from the identity. Choose generating families on both factors, possibly
infinite. Each letter either changes the lamp at the current site or moves the
cursor by one generator. Inverses are allowed. Call a word **stationary** if
its final cursor position is the identity. It may travel far in between.

## Reading one more letter

First take $A=\mathbb Z$, with adjustments by $+1$ and $-1$. The cursor group
can be arbitrary. For a stationary word $w$ of length $L$ consider the
$L$ starting positions in a period of $w^\infty$. Each gives a block of length
$L+1$, a rotation of $w$ followed by its own first letter. Call the position a
**success** if this longer block is shortest for the element it spells.
Count positions separately, even when they give identical blocks.

For a nonempty stationary word, **one success suffices**. The
[certificate theorem](../GGT/Examples/LampCertificate.lean) proves that
the following are equivalent.

* Some position succeeds.
* Every rotation of $w$ is a shortest word.
* The written length is minimal among words for all conjugates of the product.

Under these conditions, success occurs exactly at adjustment letters.
The [number of successes](../GGT/Examples/LampWindows.lean) equals the
[stable word length](StableLength.md) of the product. The empty word has no
positions and speed zero. Its rotations and powers are all shortest.

For example, on the integer line let $a$ add one and let $t$ move right.
The word $a t a t^{-1}$ sets two lamps one step apart and returns. All
rotations are shortest.

| Starting letter | Five-letter block | Word length of the product |
| --- | --- | ---: |
| First $a$ | $a t a t^{-1}a$ | 5 |
| $t$ | $t a t^{-1} a t$ | 3 |
| Second $a$ | $a t^{-1}a t a$ | 5 |
| $t^{-1}$ | $t^{-1} a t a t^{-1}$ | 3 |

The speed is two. The word $aa$ also has two successes, both spelling $aaa$.

**Zero successes alone do not determine speed.** The shortest word
$t a t^{-1}$ sets one lamp at site $1$ and returns. It is conjugate to
$a$, so there are no successes. Its $n$th power costs $n+2$ for $n>0$,
giving speed one. By contrast $a a^{-1}$ has no successes and speed zero.
The [Lean tests](../GGTTest/Examples/LampWindows.lean) cover the three-letter
example and coincident rotations. The [line calculator](LampDrift.md) handles
the input even if no position succeeds.

## Why a rotation can certify conjugacy minimality

Following Ciobanu, Hermiller, Holt and Rees,
[§1, p. 2](https://www.math.unl.edu/~shermiller2/webppr/conjugacylanguages.pdf#page=2),
call the second condition **cyclic geodesicity** and the third
**conjugacy geodesicity**. Their equivalence here holds for
[all abelian lamp groups](../GGT/Growth/LampConjugacy.lean).
Conjugacy minimality gives shortest rotations immediately, since moving a
prefix to the back conjugates the product by the inverse prefix.

For the converse, a nonempty shortest stationary word leaves a lamp lit.
Rotate to a visit to that site. The rotated product has a lit lamp at its
starting point. Conjugation of a stationary configuration with abelian lamps
translates the configuration. Every word for a conjugate must visit the
translated lit site. Cutting there and rotating back represents the original
configuration at the same cost. Hence a
[shortest rotation based at a lit site](../GGT/Growth/LampVisit.lean)
already minimises length among all conjugates.

There is a second statement for abelian lamps. Suppose a shortest stationary
word begins with a move $e$ and has tail $U$ and product $g$. Appending
$e$ gives distance $L-1$. Indeed, the map $\sigma$ that
[inverts all lamps](../GGT/Growth/LampScale.lean) preserves length, fixes
moves and sends $g$ to $g^{-1}$. Thus
$\sigma([U])=e^{-1}g^{-1}=(ge)^{-1}$. The tail is shortest and has length
$L-1$. This rules out success at a move.

## Why integer adjustments work

Return to unit adjustments of integer lamps. In a shortest word the
adjustments at any one site have the same sign. Otherwise removing an opposed
pair shortens the word without changing any moves or the product. In
particular a shortest rotation starting at an adjustment leaves that lamp
lit. It already certifies conjugacy minimality.

Repeating its first adjustment after the cursor returns adds one to the
absolute lamp value, preserving the support. One extra letter is necessary.
The [deletion proof](../GGT/Growth/LampDeletion.lean) removes a unit
of the required sign from a shortest spelling of the new element.
Together with the move calculation this gives the
[extension test](../GGT/Growth/LampExtension.lean). Conversely, any
successful extension has a shortest prefix of length $L$. It must start at
an adjustment, so the prefix certifies the whole period. This step depends
on the lamp generators. With [two-state lamps](Lamplighter.md), even the
one-letter switch word fails after a second switch.

To compute the speed, write $M=\sum_q |f(q)|$ for the final configuration $f$.
A [shortest spelling](../GGT/Growth/LampSpeed.lean) has exactly $M$ adjustments.
For $n\ge1$ the stationary product $g^n$ has the same support with values
multiplied by $n$. The same walk works, and deleting surplus adjustments
recovers a walk for $g$. Hence the [exact power formula](../GGT/Growth/LampPowers.lean)
is

$$
|g^n|=|g|+(n-1)M.
$$

The speed is $M$, equal to the success count for every cyclic geodesic.
All positions succeeding at length $L+1$ is equivalent to every power being
shortest. Indeed it gives full speed $L$, whereas a shorter spelling of any
power would lower the speed. Conversely every block lies inside a power.

## How small can the speed be?

Suppose $w$ is a stationary cyclic geodesic and every pair of lit sites
has cursor distance at most $D$. A closed tour starting at a lit site can
visit the $s$ lit sites in any order with at most $sD$ moves. Since
$s\le M$, the [diameter bound](../GGT/Growth/LampDiameter.lean) gives
$L\le (D+1)\tau(g)$. The [two-lamp family](../GGT/Examples/TwoLamps.lean)
$a t^D a t^{-D}$ with $D>0$ has speed two, length $2D+2$ and shortest
rotations. Thus the ratio $1/(D+1)$ can be arbitrarily small in a single
fixed group. See [two lamps](TwoLamps.md) for the equality cases.

For a moving cursor on the integer line the
[one-period criterion](LampDrift.md) already decides shortest powers.
The [delayed shortcuts](DelayedShortcuts.md) show why one cannot drop
the return condition for arbitrary cursor groups.

## Can we recognise the identity without computing group elements?

[Miasnikov, Vassileva and Weiß, Lemma 3.1 and Theorem 3.2](https://arxiv.org/pdf/1612.05954#page=7)
give a circuit reduction to the two factor word problems. They group
adjustments by suffixes. Our convention reads a site from the prefix already
walked. We prove [a sequential test](../GGT/Growth/LampWordProblem.lean)
using a Boolean word test for each factor. The lamps can now be nonabelian.

First test whether the cursor returns. For each prefix, take its cursor
word as a target site. Scan the input from the beginning. When a cursor
letter appears, prepend its inverse to the target word. The new target
represents the desired site relative to the current cursor. At an adjustment,
keep the letter exactly when the target word represents the identity.
Test the retained lamp letters in their original order.

These finitely many checks suffice because any nonidentity lamp must have
been visited. Repeated visits may repeat a check. Neither generating family
needs executable group operations, provided the Boolean tests are available.
For integer lamps `wordTest` supplies the lamp test by summing signed units.
The [tests](../GGTTest/Growth/LampWordProblem.lean) distinguish opposite
adjustments at one site from adjustments at different sites, and use a
wreath product as the cursor group.
