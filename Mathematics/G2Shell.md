# How many sites are on a G₂ shell?

**Sources.** [Baake and Grimm, p. 5 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=5)
give the G₂ coordination sequence and compare it with A₂.
[Bacher, de la Harpe and Venkov, Proposition 5(i), pp. 755–756](https://aif.centre-mersenne.org/item/10.5802/aif.1689.pdf#page=31)
give the distance formula in three coordinates. We use two coordinates
to enumerate the sites on six half-open sides.

Use the [root graphs](RootGraphs.md) with all roots as steps.
A site is counted once, regardless of how many shortest walks reach it.
Starting at the origin there is just one site at distance zero. At any
positive distance $n$ the number of sites in G₂ is

$$
s_{G_2}(n) = 18n-6.
$$

At $n=5$ this gives 84, compared with 30 in A₂ and 15 in the
[honeycomb enumeration](PeriodicNets.md). Only the step set changes
between the two root graphs.

## A change of coordinates

For a site $(x,y)$ put $u=x+y$ and $v=2y-x$. The long steps
$(-1,1),(2,1),(1,2)$ become $(0,3),(3,0),(3,3)$ and their negatives
transform accordingly. These are three times the A₂ steps.
A pair $(u,v)$ comes from a lattice
site exactly when $u+v$ is divisible by three. Indeed
$y=(u+v)/3$ and $x=(2u-v)/3$.

Write $m=\max(|u|,|v|,|u-v|)$, the A₂ length in these coordinates.
The G₂ length of the original site is $\lceil m/3\rceil$.
To compare with Proposition 5(i), take the sum-zero triple
$(x,-y,y-x)$. Its pairwise differences have absolute values
$|u|,|v|,|u-v|$. A largest absolute coordinate has sign opposite
to the other two, allowing zeros and ties. Thus the largest absolute
difference equals the largest sum of two absolute values.

Each allowed step changes each of $u,v,u-v$ by at most three.
For the converse, consider the strips $|u|,|v|,|u-v|\le 3(n+1)$.
For $n=0$ the original coordinates lie between $-2$ and $2$.
Checking this box gives exactly the centre and the twelve roots.
For $n>0$, if both $u,v$ exceed $3n$, subtract $(3,3)$. If only $u$
exceeds $3n$, subtract $(3,0)$. The difference $u-v$ was positive,
so it stays at least $-2$. Exchange the coordinates or reverse signs
to handle the other cases. If only $u-v$ exceeds $3n$, then $u>0$
and $v<0$, and subtracting $(3,0)$ works again. These moves reach
the smaller strips. Induction gives the upper bound.

## Which points survive?

For positive $n$ the three possible A₂ layers have radii
$3n,3n-1,3n-2$. On the first side of layer $m$ the points are
$(m,j)$ with $0\le j<m$. Around the other five sides the coordinate
sum is congruent to $m+j$ or its negative modulo three. Thus the
same rule selects sites on each side.

| Layer | Permitted offsets | Count per side |
| --- | --- | --- |
| $3n$ | $0,3,\ldots,3n-3$ | $n$ |
| $3n-1$ | $1,4,\ldots,3n-2$ | $n$ |
| $3n-2$ | $2,5,\ldots,3n-4$ for $n\ge 2$, empty at one | $n-1$ |

Equivalently each offset from $0$ through $3n-2$ picks exactly one
layer, $m=3n-(j\bmod 3)$. The [A₂ boundary](../GGT/Crystallography/HexagonSides.lean)
counts each corner on just one side. Distinct layers have distinct
A₂ lengths. This gives $6(3n-1)$ sites without duplication.

For $n\ge 2$ the three rows give $2s_{A_2}(n)+s_{A_2}(n-1)$.
At $n=1$ the third row is empty, whereas $s_{A_2}(0)=1$.
Using the comparison there would give 13 instead of 12.

## Lean declarations

- [Length](../GGT/Crystallography/G2Length.lean) proves `g2_length` and
  `g2_length_pair_sums`.
- [Shells](../GGT/Crystallography/G2Shell.lean) proves
  `boundary_mem_range_scaled`, `scaledShell_injective`, `scaled_sphere`,
  `g2_sphere_ncard` and `g2_sphere_comparison`.
- [Tests](../GGTTest/Crystallography/G2Shell.lean) connect the formula to
  the [word sphere enumerator](../GGT/Growth/WordSphereFinset.lean)
  based on [Schreier balls](SchreierBalls.md). They check the first-shell
  exception and execute the enumeration through radius six, giving
  $1,12,30,48,66,84,102$.
