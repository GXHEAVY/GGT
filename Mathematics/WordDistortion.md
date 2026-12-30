# How far can a subgroup stretch?

**Sources.** Druţu and Kapovich,
[equation (8.12) and Proposition 8.98(1–3, 5), pp. 285–286](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305),
give the maximum and its comparison properties. Davis and Olshanskii,
[Definition 1.2 and discussion, pp. 238–239](https://ems.press/content/serial-article-files/29732#page=2),
specify the infinite subgroup hypothesis for the linear lower bound.
We use their [multiplicative comparison, Definition 3.1, p. 244](https://ems.press/content/serial-article-files/29732#page=8).

Let $f:G\to H$ be an injective homomorphism. Fix finite generating
families $P,Q$ of $G,H$ respectively. Regard $G$ as a subgroup by
means of $f$. A short word in $H$ may represent an element requiring
a long word in $G$. At a natural number radius $r$ write

$$
\Delta_f(r)=\max\{|x|_P: |f(x)|_Q\le r\}.
$$

The identity qualifies. Only finitely many elements qualify, because
the ambient ball is finite and $f$ is injective. The maximum is
exactly the [two-point distortion](Distortion.md) in these metrics.
Indeed replacing $x,y$ by $1,x^{-1}y$ preserves their distance and
the distance between their images. This explains why a single origin
suffices here.

## How to compare two calculations

* [Changing both generating families](ChangeGenerators.md) gives
  $\Delta_f(r)\le c\Delta'_f(cr)$ for some positive integer $c$
  and every $r$, and a bound in the other direction by exchanging
  the families. Take the larger of the constants comparing intrinsic
  and ambient lengths.
* If $g:H\to K$ is another injective homomorphism and $K$ has
  a finite generating family, then
  $\Delta_{g\circ f}(r)\le\Delta_f(\Delta_g(r))$.
  First bound the length in $H$, then the length in $G$.
* The map $f$ is a [quasi-isometric embedding](QuasiIsometry.md)
  exactly when $\Delta_f(r)\le cr$ for some positive integer $c$
  and every $r$. The forward word-length inequality follows by
  bounding the images of generators. The reverse affine estimate
  absorbs its additive term at positive integer radii. At zero
  use injectivity.

## When is there a linear lower bound?

There is a positive integer $c$ with $r\le c\Delta_f(cr)$ for all
$r$ **if and only if** $G$ is infinite. In an infinite group one
can take an element of each length $r$. Its image has length at
most $cr$ by the generator bound. This even gives
$r\le\Delta_f(cr)$. For finite $G$ the intrinsic lengths are bounded.

Consequently an infinite subgroup of [finite index](FiniteIndexGrowth.md)
has both bounds, since its inclusion is a quasi-isometry.
Proposition 8.98(2–3) needs the qualification for the lower comparison.
Even for the identity of the trivial group, an isometry of index one,
$\Delta_f$ is identically zero. No rescaling can give the lower bound,
even eventually as in [Definition 1.4, p. 2](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=22).

## An exact quadratic example

Embed the integers with unit step as the [Heisenberg centre](Heisenberg.md).
Use the two standard horizontal generators in the ambient group.
The exact answer is

$$
\Delta_f(r)=\left\lfloor r/4\right\rfloor
             \left\lfloor(r+2)/4\right\rfloor.
$$

For example the maximum at radius ten is six. The central length
test gives this product as the upper bound on the absolute exponent.
Taking the product itself as exponent attains it.
Compare [Blachère, Theorem 2.2, I.1, p. 23](https://www.impan.pl/shop/en/publication/transaction/download/product/87092#page=3).
For a positive exponent $k$ the central length is
$2\lceil 2\sqrt{k}\rceil$. With $m=\lfloor r/2\rfloor$ the
condition becomes $4k\le m^2$. The largest allowed nonnegative
exponent is $\lfloor m^2/4\rfloor$, the same product by parity of $m$.

## Lean declarations

[WordDistortion](../GGT/Growth/WordDistortion.lean) defines
`Group.Generators.wordDistortion`. The theorems `wordDistortion_max`
and `distortion_eq_wordDistortion` only need the ambient family finite.
Use `wordDistortion_change`, `wordDistortion_comp_le`,
`isQuasiIsometricEmbedding_iff_wordDistortion`, `wordDistortion_lower_iff`
and `wordDistortion_finiteIndex` for the comparisons.
[HeisenbergDistortion](../GGT/Examples/HeisenbergDistortion.lean)
proves `central_wordDistortion`. The [tests](../GGTTest/Growth/WordDistortion.lean)
check the metric instances, radius ten, composition, finite index,
finite groups and the trivial group.
