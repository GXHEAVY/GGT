# How does word growth constrain the boundary?

**Sources.** [Druţu and Kapovich, Corollary 8.93, p. 284](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=304)
give the two orders for groups of polynomial or exponential growth.
[Correia and Troyanov, Corollaries 3.7–8, p. 10](https://arxiv.org/pdf/2308.15376#page=10)
use lower bounds and give more precise constants or asymptotics.
We recover the orders for positive integer degrees and ordinary
exponential growth. Correia and Troyanov also treat stretched
exponential growth. We have not formalised that case.

Fix a group and a finite generating family. Write $V(r)$ for the size
of its closed word ball. Use right steps by generators or their inverses.
For a **finite** set $F$ let $B$ be either the set of all inside endpoints
or the set of all outside endpoints of edges leaving $F$. Put $N=|F|$.
Either growth hypothesis below forces the group to be infinite.
Each result gives a constant independent of $F$ and of that choice of $B$.

## Power growth from below

If $r^d\preceq V(r)$ in the [growth order](GrowthTypes.md), with $d$
a positive integer, then for every nonempty $F$ we have

$$
N^{d-1}\le K |B|^d.
$$

For $d>1$ taking the $(d-1)$st root gives the exponent $d/(d-1)$ in
the book, with a change of constant. At $d=1$ the integer form still
implies that the boundary is nonempty. For the integral
[Heisenberg group](Heisenberg.md) the growth degree is four, so
$N^3\le K|B|^4$.

To see why, pass from the growth comparison to positive integers $a,b$
such that $n^d\le a V(bn)$ for all natural $n$. Choose the least $k$
with $k^d\ge 2aN$. Then $V(bk)\ge 2N$, so the
[ball estimate](Isoperimetry.md) gives $N\le 2bk|B|$.
Since $k\ge 2$, we have $k\le 2(k-1)$ and hence $k^d\le 2^d(2aN)$.
Raise the ball estimate to the power $d$ and cancel $N$.
This gives $K=(2b)^d 2^d(2a)$.

## Exponential growth from below

If $\exp(r)\preceq V(r)$, then for $N\ge 2$ we have

$$
\frac{N}{\ln N}\le K |B|.
$$

Here $2^n\le e^n$ supplies a comparison $2^n\le a V(bn)$ with
positive integers $a,b$. For $N\ge 1$ let $m=\lfloor\log_2 N\rfloor$.
Take $k=a+m+2$. Since $2^a\ge a$ and $2^{m+2}\ge 2N$ we again have
$V(bk)\ge 2N$. The integer estimate $N\le 2bk|B|$ includes singletons
and holds trivially at zero with the natural number logarithm set to zero.
For $N\ge 2$ use $k\le(a+3)m$ and $m\le\ln N/\ln 2$.
Thus $K=2b(a+3)/\ln 2$ works.

For a [restricted wreath product](Lamplighter.md) with nontrivial lamp
group and infinite base, the switch and move generators give
$2^n\le V(2n)$ when both generating families are finite. This gives
$K=16/\ln 2$. The allowed boundary fraction can decrease with $N$.
The amenable lamplighter group shows why exponential growth alone
cannot force [uniform expansion](Doubling.md).

## Lean declarations

In [BoundaryGrowth](../GGT/Growth/BoundaryGrowth.lean) the namespace
`Group.Generators` contains `exists_power_boundary` and
`exists_log_boundary` for growth classes. Use `boundary_of_power_bound`,
`boundary_of_two_pow` and `log_boundary_of_two_pow` with explicit
comparisons. The [tests](../GGTTest/Growth/BoundaryGrowth.lean) prove
the Heisenberg and wreath product applications and the singleton
estimate in degree one for an infinite group.
