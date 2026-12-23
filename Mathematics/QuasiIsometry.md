# Can a change of geometry hide a dimension?

**Sources.** Clara Löh, *Geometric Group Theory*,
[§4.1 and Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97)
for quasi-isometries, [Proposition 5.2.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
for growth, and [Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141)
for lattice rank. [Appendix A.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=200)
includes an earlier Lean treatment of the quasi-inverse criterion.

## What changes if we allow bounded errors?

The inclusion of the even integers into the integers misses every odd number.
Still, every integer is at most one unit from the image. Counting double steps
on the source and single steps on the target changes distances by a factor of two.
The [formal example](../GGTTest/Growth/EvenIntegers.lean) uses the generators
obtained by Schreier rewriting for the subgroup.

A **quasi-isometric embedding** $f:X\to Y$ controls distances in both directions.
Our convention uses constants $A\ge 1$ and $B\ge 0$ such that for all $x,x'$,

$$
d_Y(fx,fx')\le A\,d_X(x,x')+B,\qquad
d_X(x,x')\le A\,d_Y(fx,fx')+B.
$$

The second inequality gives a lower bound on the image distance. For instance,
a constant map out of the integer line would force all distances to be at most
$B$. The additive error allows nearby points to have the same image.

A **quasi-isometry** also requires every target point to lie within a fixed
distance of the image. For each target point, choose a source point whose image
is that close. The two distance estimates show that this choice defines a
quasi-isometric embedding in the reverse direction. Both composites move points
by a bounded amount. Lean proves the converse criterion and closure under
composition as well.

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
