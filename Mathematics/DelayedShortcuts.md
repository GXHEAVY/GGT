# How late can the first shortcut appear?

**Sources.** [Mercier, Proposition 2.5](https://arxiv.org/pdf/1610.07868#page=6)
gives the distance formula for the restricted wreath product with separate
moves and adjustments. [Button, proof of Theorem 2.9](https://arxiv.org/pdf/2603.06139#page=11)
uses the shift and an adjacent swap on the integers to generate the second
Houghton group. We use this group as the cursor for a periodic word with
an exactly quadratic first failure.

For a signed word $W$ of length $L$, the
[window test](StableLength.md#what-can-one-period-tell-us) at $k$ asks
whether every block of length at most $k$ in every finite repetition of $W$
is shortest. In one fixed three-generator group there are periods of every
length $L=3n+2$ for $n\ge0$ whose product $g$ has stable length one, but
the test passes exactly for

$$
k\le\frac{L(L+4)}3.
$$

In particular, for every integer $c\ge0$ and every $\varepsilon>0$ there
is such a word passing at $k=cL$ with $\tau(g)/L<\varepsilon$.
These elements have infinite order. They are not proper powers, even as
group elements.

## One leg versus a complete tour

Use integer lamps and any cursor group $Q$. Take a word $U$ of positive
length $d$ for a cursor element $q$. Assume $q^m=1$ with $m\ge2$ and

$$
|q^i|\ge d\qquad(1\le i<m).
$$

Thus $q$ has order $m$ and $U$ is shortest. Start with one positive unit
adjustment $a$ and put $W=aU$. It has length $L=d+1$. The cursor moves
after one copy, so the [stationary criterion](LampWindows.md) cannot yet
be applied. After $m$ copies the cursor returns to the identity and leaves
a unit at each site $1,q,\ldots,q^{m-1}$.

These $m$ sites have pairwise distance at least $d$, since each difference
is a nonidentity power of $q$. By the
[separated-site lower bound](../GGT/Growth/LampSeparation.lean), a closed
walk through them costs at least $md$ moves. Our word $W^m$ achieves this
and uses just $m$ adjustments. Its starting site is lit, so it is a
conjugacy geodesic and all its rotations are shortest.

At length $mL+1$, a window beginning with a cursor move fails. Meanwhile
$\tau(g^m)=m$, the total lamp mass. Homogeneity gives $\tau(g)=1$.
[Replacing a period by several copies](../GGT/Presentation/RepeatedPeriod.lean)
leaves the test unchanged. This proves the exact threshold $mL$ for $W$
itself. [LampOrbit](../GGT/Examples/LampOrbit.lean) proves both conclusions.

## A fixed group with an explicit quadratic threshold

In [ShiftSwap](../GGT/Examples/ShiftSwap.lean), let $t(i)=i+1$ and
$b=(0\ 1)$ as permutations of the integers. We use the subgroup they
generate. Button uses the inverse shift, which gives the same signed
generating set. [Lehnert, §3, pp. 5–6](https://arxiv.org/pdf/math/0703636#page=5)
describes the adjacent swaps along a moving cursor. Our wreath product
has the three generators $a,t,b$.

For $m=n+2$ use

$$
U=(bt)^n b t^{-n}.
$$

This word spells the cycle $(0\ 1\ \dots\ m-1)$ as a product of adjacent
swaps and has length $3n+1$. To check that every nonidentity power costs
at least this much, write a candidate word as a list of swaps followed by
its net shift. Each swap acts between the current shift $j$ and $j+1$.
The [trace of the word](../GGT/Examples/ShiftSwapTrace.lean) records all
these $j$. The net shift is zero because the cycle fixes every sufficiently
large integer.

For $0<i<m$, the $i$-th power moves some point across every cut between
$j$ and $j+1$ for $0\le j\le m-2$. Indeed take
$x=\max(0,j+1-i)$. Then $x\le j<x+i<m$, so this power sends $x$ to
$x+i$. Without a swap at $j$ the cut would be preserved. Hence the trace
contains at least $m-1$ swaps. Reaching the cut at $m-2$ and coming back
takes at least $2(m-2)$ shifts. Together these give
$3m-5=3n+1$ letters.
[ShiftSwapLength](../GGT/Examples/ShiftSwapLength.lean) proves this lower
bound for all $m\ge2$, including composite $m$.

Now $L=3n+2$ and $mL=L(L+4)/3$. The
[fixed-group result](../GGT/Examples/ShiftSwapLamps.lean) also rules out
proper powers. The [sum of all integer lamp values](../GGT/Growth/LampProduct.lean)
is a homomorphism and sends $g$ to one, so $g$ has no proper root.

```lean
import GGT.Examples.ShiftSwapLamps

open ShiftSwap

example : lamps.HasLocalPowers 32 (lampPeriod 2) ∧
    ¬ lamps.HasLocalPowers 33 (lampPeriod 2) := by
  rw [lampPeriod_quadratic, lampPeriod_quadratic, length_lampPeriod]
  decide
```

Here $m=4$ and $L=8$. The [regression tests](../GGTTest/Examples/ShiftSwapLamps.lean)
evaluate the signed word length and swap trace and prove these two window
outcomes. The window proofs use the general theorem. They do not enumerate
a ball in the wreath product.

## How far does the argument extend?

The quadratic family rules out a uniform linear cutoff. It does not rule
out larger computable cutoffs. Different cursor groups can give stronger
conclusions. In [LampDelay](../GGT/Examples/LampDelay.lean), choose a
shortest element of prime order $p$. Every nonidentity power has order
$p$, so the required separation holds with $m=p$. For a prescribed test
length $F(L)$, it suffices to find cursor elements of arbitrarily large
prime orders $p$ with

$$
p>F(j)\qquad (j\le |q|+1).
$$

The Lean hypothesis in `exists_delayed_sparse_prime_period` uses a
specific budget. For every lower bound on $p$, it asks for an index $n$
and an element of prime order $p$ above that bound, of length at most
$4n+4$, with $p>F(j)$ for every $j\le4n+5$.

Checking all smaller arguments matters because passing to a shortest
element of order $p$ can shorten the period. The cursor alphabet must
be finite here. Then finite balls contain only finitely many element
orders, so these shortest lengths are unbounded.

For a countable family of tests $f_i$, apply this argument to
$F(L)=\max_{i\le L} f_i(L)$. One such cursor group handles all the tests
in the family. [LampDiagonal](../GGT/Examples/LampDiagonal.lean) applies
the countability of the computable functions $\mathbb N\to\mathbb N$.
The enumeration is set-theoretic. This transfer alone makes no assertion
about deciding equality in the cursor group.

The [four-generator construction](NoWindowBound.md) gives a single group
that also has a word problem algorithm. It uses a sparse sequence of
prime orders with [computable bounded observations](../GGT/Examples/ComputableApprox.lean).
In [the integrated result](../GGT/Examples/NoWindowBound.lean),
`DelayedCursor.exact_delay` gives the exact threshold with $p>F(L)$ for
every total computable $F$ and arbitrarily large $L$, while
`DelayedCursor.wordTest_iff` proves correctness of the identity test.

## What changes when geodesics form a regular language?

As in [Hermiller, Holt and Rees, §1](https://www.math.unl.edu/~shermiller2/webppr/starfreegeodesic.pdf#page=1),
consider the language of **all** shortest words for the given generators.
Suppose a deterministic finite automaton with $N$ states recognises it.
It suffices to check that $W^N$ is shortest. The $N+1$ states after
$0,1,\ldots,N$ whole periods include a repetition. Subsequent states
at period boundaries therefore repeat earlier ones. All those earlier
states accept, since every prefix of $W^N$ is shortest. Hence every
power is shortest and $\tau([W])=L$.

[RegularPowers](../GGT/Presentation/RegularPowers.lean) proves the bound.
Both fixed generating families above violate it, so
[neither language is regular](../GGT/Examples/NonregularLamps.lean).
The [tests](../GGTTest/Examples/NonregularLamps.lean) apply the bound to
stable length and check both conclusions. These statements leave open
the existence of a regular choice of one shortest word per element.
