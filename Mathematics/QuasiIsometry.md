# Can a change of geometry hide a dimension?

**Sources.** Clara Löh, *Geometric Group Theory*,
[Definition 4.1.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=95)
for quasi-isometries, [Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97)
for the quasi-density criterion, [Proposition 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
for growth, and [Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141)
for lattice rank. [Appendix A.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=200)
includes an earlier Lean treatment of the quasi-inverse criterion.

## What changes if we allow bounded errors?

The inclusion of the even integers into the integers misses every odd number.
Still, every integer is at most one unit from the image. With the inherited
metric on the even integers, the distance from 0 to 2 is 2. With the word
metric for the generator 2, it is 1. In the first case inclusion preserves
distances and in the second it doubles them. The [Lean example](../GGTTest/Growth/EvenIntegers.lean)
proves quasi-isometry for the subgroup generators obtained by Schreier rewriting.

A **quasi-isometric embedding** $f:X\to Y$ controls distances in both directions.
Our convention uses constants $A\ge 1$ and $B\ge 0$ such that for all $x,x'$,

$$
d_Y(fx,fx')\le A\,d_X(x,x')+B,\qquad
d_X(x,x')\le A\,d_Y(fx,fx')+B.
$$

Löh's lower estimate $d_Y\ge d_X/c-b$ rearranges to $d_X\le c d_Y+cb$.
Together with her upper estimate $d_Y\le c d_X+b$, this gives our bounds
with $A=\max(1,c)$ and $B=\max(b,cb)$. Conversely, dividing our second
bound by $A$ gives $d_Y\ge d_X/A-B/A$. Taking $c=A$ and $b=B+1$ works
in both of Löh's inequalities even when $B=0$, since she requires $b>0$.

The additive error allows nearby points to have the same image. They must
be at most $B$ apart, so a constant map out of the integer line cannot be a
quasi-isometric embedding.

Löh calls a quasi-isometric embedding a **quasi-isometry** if it has a quasi-inverse
which is also a quasi-isometric embedding. Each composite must move points
by a uniformly bounded distance. We use the equivalent condition in
Proposition 4.1.10 as our definition. The image must be **quasi-dense**,
meaning that every target point lies within a fixed distance of the image.

Given quasi-density, choose a nearby image point for each target point and
send the target point to its chosen preimage. The two estimates above make
this a quasi-inverse. Conversely, a bound on how far the composite moves
target points gives the density radius. See
[`Metric.quasiIsometry_iff`](../GGT/Metric/QuasiIsometry.lean).

## Why the gaps between cubes matter

[Löh and Uschold, sheet 6, exercise 3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=219)
ask about the integer cubes with distance inherited from the real line.
If $f$ is a quasi-isometry from the integers with density radius $r$, then
consecutive images are at most $A+B$ apart. Every point can reach the image
in one step of length at most $r$. Hence [one bound](../GGT/Metric/IntegerLine.lean)
$R=\max(A+B,r)$ works for **every** partition into two nonempty parts.
Some step of length at most $R$ must cross the partition.

For any proposed $R$, choose a positive integer $n$ so large that
$(n+1)^3-n^3>R$. Partition the cubes at $n^3$. No step of length at most
$R$ can cross this gap. This proves [the obstruction](../GGTTest/Exercises/IntegerCubes.lean).
If the bound could depend on the partition, just choosing one point on
each side would give such a bound in any metric space.

## When do maps have the same effect?

[Löh, Proposition 4.1.11 and Remark 4.1.12](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=98)
identify maps whose corresponding outputs are uniformly close. For example,
translation by one on the integer line and the identity differ by one everywhere.
Doubling is also a quasi-isometry, but its distance from the identity at $n$ is
$|n|$, so the two represent different arrows.

Moving the output of a map by at most $r$ changes the distance between two
outputs by at most $2r$ and increases a coarse density bound by at most $r$.
Precomposition preserves the bound $r$. Postcomposition by an embedding
with constants $A,B$ replaces it by $Ar+B$. Thus [finite distance](../GGT/Metric/FiniteDistance.lean)
is compatible with composition. This gives [QMet](../GGT/Metric/QMet.lean),
with metric spaces as objects and classes of quasi-isometric embeddings as arrows.
We compose $X$ to $Y$ with $Y$ to $Z$, correcting the domain of the second
map in the displayed composition in Remark 4.1.12.

A quasi-inverse gives an inverse arrow. Conversely, an inverse arrow has a
representative whose composite with the original map moves every target point
a bounded distance. This gives coarse density. By [Definition 4.1.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=100),
the automorphisms form the quasi-isometry group. On a bounded space all maps
to itself are at finite distance, so this group is trivial.

[Definition 4.6.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=131)
allows functors on QMet or on a subcategory. A functor on all of QMet takes
quasi-isometric spaces to isomorphic objects. For a restricted domain this
argument requires both arrows of the isomorphism to belong to it.
[Lean examples](../GGTTest/Metric/QMet.lean) check restriction to a full
subcategory and transport of automorphism groups.

## Counting with collisions

Take finitely generated groups with word distances from finite generating
families. Let $v$ and $w$ be their respective ball counts. A source ball of
radius $r$ maps into a ball of radius $Ar+B$ centred at the **image of its
centre**. A left translation puts that ball at the identity without changing
its size. No homomorphism assumption is needed.

If two points have the same image, they are at most $B$ apart. Each nonempty
fibre therefore lies in a ball of radius $B$ around any one of its points.
All such source balls have the same finite size $M$. Counting by fibres gives

$$
v(r)\le M\,w(\lfloor Ar+B\rfloor).
$$

The [metric argument](../GGT/Metric/BallGrowth.lean) only needs a uniform bound
on the size of source balls of fixed radius and finiteness of target balls.
This also works on [periodic graphs](PeriodicGraphs.md). The
[wallpaper group](WallpaperP4.md) gives a sharper example of the counting step
when four orientations bound the size of each fibre directly.

We write $v\preceq w$ when $v(r)\le a\,w(ar+b)+b$ for fixed positive integers
$a,b$ and every natural radius. For monotone counts, [`GrowthLE.iff_real`](../GGT/Growth/Comparison.lean)
proves equivalence with the real-radius convention after extending each count
by rounding down. A quasi-isometry gives domination both ways. For positive
monotone counts the additive errors can be absorbed into multiplicative
constants, including a separate bound at zero. This preserves subexponential
growth and any specified polynomial degree.

## What rank tells us

If the source grows like $r^d$ and the target like $r^e$, domination implies
$d\le e$. Otherwise the bounds would give $r^{e+1}\le K r^e$ for every positive
integer $r$. Taking $r=K+1$ is a contradiction.

Conversely, if $d\le e$, pad a vector in $\mathbb Z^d$ with zeros and project
back to its first $d$ coordinates. Both maps are homomorphisms and satisfy
linear length bounds. Their composite on the smaller lattice is the identity,
so the inclusion is a quasi-isometric embedding. When the dimensions agree,
[changing generators](ChangeGenerators.md) gives a quasi-isometry.

Now take two groups with [finite-index lattices](FiniteIndexGrowth.md) of ranks
$d$ and $e$. Each lattice inclusion is a quasi-isometry. Schreier rewriting
controls distances on the subgroup, and the longest coset representative
bounds the distance to it. Composing with the inclusions and their quasi-inverses
gives the same classification for these groups.

| Map from the first group to the second | Exactly when |
| --- | --- |
| A quasi-isometric embedding exists | $d\le e$ |
| A quasi-isometry exists | $d=e$ |

Thus $\mathbb Z^2$ and $\mathbb Z^3$ are distinguishable at large scale.
The translation inclusion into $p4$ is a quasi-isometry, and even a
quasi-isometric embedding of $\mathbb Z^3$ into $p4$ is impossible.

## Reusing the proofs

- [`Metric.QuasiIsometry.exists_quasiInverse`](../GGT/Metric/QuasiIsometry.lean) works independently of groups.
- [`Group.Generators.growthEquiv_of_quasiIsometry`](../GGT/Growth/QuasiIsometry.lean) takes the two generating families explicitly.
- [`Group.Generators.isQuasiIsometry_of_finiteIndex`](../GGT/Growth/FiniteIndexMetric.lean) accepts an injective homomorphism with finite-index image.
- [`Group.Generators.exists_quasiIsometry_iff_of_lattices`](../GGT/Growth/LatticeMetric.lean) takes both lattice embeddings. The same module gives the one-sided embedding theorem.
- [`GGT.Examples.LatticeComparison`](../GGT/Examples/LatticeComparison.lean) applies these results to concrete groups.
