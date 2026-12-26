# How fast does a cyclic orbit escape?

**Sources.** Michigan Math 636, *Outer automorphism groups of free groups*,
[§22, Exercise 36 and Definition 22.2](https://public.websites.umich.edu/~alexmw/Math636Notes.pdf#page=71)
ask for the limit defining stable translation length and its independence of
the starting point. The notes allow asymmetric metrics. We use a symmetric
pseudometric, so distinct points may be at distance zero.
[Genevois, p. 344](https://content.ems.press/assets/public/full-texts/serials/ggd/19/1/14298220/online/10.4171-ggd-822.pdf#page=2)
describes the same limit for metric spaces and the case of a Cayley graph.

Let a group $G$ act by isometries on $X$. Fix $x\in X$ and $g\in G$.
The **stable translation length** measures how fast the orbit moves away
from its starting point. It is the limiting average

$$
\tau(g)=\lim_{n\to\infty}\frac{d(x,g^n x)}{n}.
$$

This is $\hat\tau$ in the notes. They reserve $\tau$ for the infimum of
one-step displacements over all starting points. The reflection $i\mapsto 1-i$
on the integers shows why the distinction matters. Its minimum displacement
is one, yet every second step returns to the start and its stable length is zero.

## Why the starting point disappears

Write $a_n(x)=d(x,g^n x)$. Stopping first at $g^m x$ and using the isometry
$g^m$ gives $a_{m+n}(x)\le a_m(x)+a_n(x)$. The terms are nonnegative, so
Fekete's lemma gives convergence and
$\tau(g)=\inf_{n\ge 1} a_n(x)/n$. In particular $\tau(g)\le d(x,gx)$.

Changing the start from $x$ to $y$ costs at most $d(x,y)$ at each end of the
journey. Thus $|a_n(x)-a_n(y)|\le 2d(x,y)$ for every $n$. Dividing by $n$
removes this error. More generally, if $d(x,g^n x)\le A\,d(y,h^n y)+B$
for every natural $n$, then $\tau(g)\le A\tau(h)$ even for actions on
different spaces. The [Lean development](../GGT/Metric/StableLength.lean)
uses Mathlib's `Subadditive.tendsto_lim` for convergence and
`stableLength_le_mul_of_dist_le` for the comparison.

Moving the start to $hx$ gives $\tau(hgh^{-1})=\tau(g)$. Taking every
$k$th term for $k>0$ gives $\tau(g^k)=k\tau(g)$. Symmetry gives the same
displacement for $g$ and $g^{-1}$, so the formula for every integer $k$
is $\tau(g^k)=|k|\tau(g)$. Finite order therefore forces zero stable length.

## When does the orbit preserve distances up to a constant factor?

For all $m,n\in\mathbb Z$ the [orbit bounds](../GGT/Metric/StableLength.lean)
are

$$
|m-n|\tau(g)\ \le\ d(g^m x,g^n x)\ \le\ |m-n|d(x,gx).
$$

The upper bound counts steps. For the lower bound move one endpoint back to
$x$ and use $\tau(g^{m-n})\le d(x,g^{m-n}x)$. If $\tau(g)>0$, these bounds
give a [quasi-isometric embedding](QuasiIsometry.md) with zero additive error.
Conversely, such an embedding, even with additive error, gives
$n\le A\,d(x,g^n x)+B$ for natural $n$. Taking the limit after division
forces $1\le A\tau(g)$.

```lean
import GGT.Metric.StableLength

example {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] (g : G) (x : X) :
    0 < MulAction.stableLength g x ↔
      Metric.QuasiIsometricEmbedding (fun n : ℤ ↦ g ^ n • x) :=
  MulAction.stableLength_pos_iff g x
```

For translation by three on the integer line both bounds give $3|m-n|$.
The [Lean examples](../GGTTest/Metric/StableLength.lean) check speed three,
speed six for the inverse square and the obstruction from finite order.

## Reading the answer on a tree

[De la Harpe and Préaux, p. 10](https://www.i2m.univ-amu.fr/perso/jean-philippe.preaux/PDF/JPP-PH15dec09.pdf#page=10)
describe the [three cases for a tree automorphism](TreeAutomorphisms.md).
For an action by graph automorphisms we use the distance on vertices, with
one unit per edge. No bound on vertex degrees is needed.

| Action of the element | Stable length | Reason |
| --- | --- | --- |
| Fixes a vertex | $0$ | Start there. |
| Swaps the endpoints of an edge | $0$ | Its square fixes an endpoint. |
| Translates a geodesic line by $m>0$ edges | $m$ | On the line the distance after $n$ steps is $nm$. |

The [tree results](../GGT/Tree/StableLength.lean) show that the stable length
is a nonnegative integer. The cyclic orbit map is quasi-isometrically embedded
exactly in the third case. The computation along a geodesic line works in any
connected graph. In the [two-orbit example](../GGTTest/Tree/StableLength.lean)
the group acts by even shifts, so the element of coordinate three has speed
six from either orbit.

## Word metrics

For a generating family $P$ use left multiplication and start at the identity.
The [stable word length](../GGT/Growth/StableWordLength.lean) is
$\tau_P(g)=\lim_n |g^n|_P/n$. The family can be infinite.
If a homomorphism $f$ sends every generator to a word of length at most $C$
in a target family $Q$, then $\tau_Q(f(g))\le C\tau_P(g)$.
Between two finite generating families of the same group this comparison
works both ways for the identity map. In particular,
`stableWordLength_eq_zero_iff` proves that vanishing is independent of
the finite generating family.

**Infinite order alone does not imply positive speed.**
[Cyr, Franks, Kra and Petite, Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6)
discuss distortion in Baumslag–Solitar groups. In $\mathrm{BS}(1,q)$ with
integer $q>1$, the relation $tat^{-1}=a^q$ implies
$\tau_P(a)=q\tau_P(a)$ by conjugacy invariance and homogeneity.
The [checked example](../GGTTest/Growth/StableWordLength.lean) gives
both infinite order and zero speed, for any generating family.

## What can one period tell us?

[Antolín and Ciobanu, Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
connect cyclic permutations with local geodesicity in powers. Here is a
[finite test](../GGT/Presentation/PeriodicWindow.lean) for an arbitrary
period $w$ of length $L$ and an arbitrary window length $k$.

Read $w$ over and over. Starting at each of the $L$ positions in the
first copy, read $k$ letters and check whether their product has length
$k$. Write $E_k(w)$ for the successful starting positions. Count the
positions separately even when the blocks agree. Every shorter block is
a prefix of one of these blocks, after shifting by a whole number of
periods. Prefixes of shortest words are shortest. Thus all $L$ checks pass
exactly when **every** block of length at most $k$ in **every** finite
repetition is shortest. The empty period has no starting positions and
satisfies this condition for all $k$. Replacing a nonempty period by
[a positive number of copies](../GGT/Presentation/RepeatedPeriod.lean)
preserves the condition.

For $k=L$ these blocks are exactly the [rotations](../GGT/Presentation/Rotations.lean)
of $w$. Call a word with every rotation shortest a **cyclic geodesic**.
A [conjugacy geodesic](../GGT/Presentation/Conjugacy.lean) has minimum
length among all words representing conjugates of its product. It is
cyclically geodesic because moving a prefix to the end conjugates that
product. We follow the distinction of
[Ciobanu, Hermiller, Holt and Rees, §1](https://arxiv.org/pdf/1401.7203#page=2).

For a finite alphabet with decidable equality in the group,
`windowOffsets` uses the finite word sphere of radius $k$. Running it
requires executable operations and generators. On the integer line with
unit steps, $w=++-$ and $k=2$ give just offset zero. The other two blocks
are $+-$ and $-+$. The [tests](../GGTTest/Presentation/PeriodicWindow.lean)
also run the check across several copies.

## When do powers stay shortest?

Let $g$ be the product of $w$. The [exact criterion](../GGT/Presentation/StablePowers.lean)
is $\tau_P(g)=L$ if and only if every repetition is shortest, equivalently
if every window test passes at every length. Indeed, for each $n$,

$$
n\tau_P(g) = \tau_P(g^n) \le |g^n|_P \le nL.
$$

Equality of the endpoints forces equality throughout. Conversely, if every
power has length $nL$, take the limit. This asks for the given spelling to
be shortest as well. For instance, a word containing a cancelling pair
cannot pass even if its product has a different spelling that does.

In a hyperbolic word metric a **single** test bounds the speed from below.
[Touikan, Theorem 3.8.4](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
motivates the local-to-global argument. With the library's
[vertex Gromov product convention](../GGT/Presentation/LocalPowers.lean),
choose an integer $r>4\delta$. If every $2r$-window is shortest, the
finite-power bound $nL\le 2|g^n|_P$ gives $\tau_P(g)\ge L/2$.

```lean
import GGT.Presentation.StablePowers

example {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (w : List (ι × Bool)) :
    P.stableWordLength (P.wordProd w) = w.length ↔
      ∀ k, P.HasLocalPowers k w :=
  P.stableWordLength_eq_length_iff_all_windows w
```
