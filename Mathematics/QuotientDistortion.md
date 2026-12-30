# When does a finite kernel preserve subgroup distortion?

**Sources.** [Druţu and Kapovich, Proposition 8.98(4), p. 286](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=306)
compare two quotient projections. We check their
[Definition 1.4, p. 2](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=22)
and use the all-radii bounds of
[Davis and Olshanskii, Definition 3.1, p. 244](https://ems.press/content/serial-article-files/29732#page=8).

Let $H$ be a finitely generated subgroup of a finitely generated
group $G$. Divide $G$ by a finite normal subgroup $K$. Use the
image $\bar H$ in $G/K$. The kernel on $H$ is $H\cap K$, so
$\bar H$ is isomorphic to $H/(H\cap K)$. Writing $H/K$ literally
as in the proposition requires $K\le H$.

Choose any finite generating families for the four groups. Compare
the [subgroup distortion functions](WordDistortion.md) $\Delta$ and
$\bar\Delta$ before and after projection. Each measures the largest
intrinsic length among subgroup elements of ambient length at most $r$.

* Allowing additive errors, the two functions always agree up to
  [affine comparison](QuasiIsometry.md#counting-with-collisions).
* With only multiplicative rescaling, they agree **unless $H$ is
  nontrivial and contained in $K$**. In particular every infinite
  subgroup passes this test. A nontrivial finite image suffices too.

Here multiplicative comparison requires a positive integer $C$ with
$\Delta(r)\le C\bar\Delta(Cr)$ at every natural radius $r$ and the
reverse inequality with the two functions exchanged and its own constant.

## Where the error comes from

Both projections have [finite kernel](Commensurability.md). Choose a
common positive integer $c$ for their word length bounds. On each
projection the length on either side is at most $c$ times the length
on the other side plus $c$.

Take an element attaining $\Delta(r)$. Its image has ambient length at
most $cr+c$, so its projected intrinsic length is at most
$\bar\Delta(cr+c)$. Conversely lift an element attaining $\bar\Delta(r)$
to $H$. Its ambient length is at most $cr+c$ because the projections
commute with inclusion. Applying the intrinsic bounds gives

$$
\Delta(r)\le c\bar\Delta(cr+c)+c,\qquad
\bar\Delta(r)\le c\Delta(cr+c)+c.
$$

## Removing both errors

Suppose $\bar\Delta(t)\ge 1$ for some $t$. For every $r\ge 1$ set
$C=2c+t$. Then $Cr\ge cr+c$ and $Cr\ge t$. By monotonicity,
$\Delta(r)\le C\bar\Delta(Cr)$. At zero both functions vanish.
A nonidentity element supplies such a $t$ by taking its ambient length.
Apply the same argument in reverse. If both subgroups are trivial,
the two functions are identically zero.

For a failure take $G=\mathbb Z\times C_2$ with the unit step and
the involution, and $H=K$ the second factor with its usual generator.
Every positive integer radius gives $\Delta(r)=1$, while
$\bar\Delta$ vanishes everywhere. More generally a nontrivial subgroup
lost under projection has positive distortion from some radius onwards.
This rules out even the eventual comparison of Definition 1.4.
In the same group the first factor maps isomorphically to the quotient,
although $K$ is not contained in that factor.

## Using the result in Lean

[QuotientDistortion](../GGT/Growth/QuotientDistortion.lean) uses
injective homomorphisms for inclusions. In its notation the source
of $f$ is the subgroup and the target is the ambient group.

* `wordDistortion_quotient` gives affine equivalence for the
  induced embedding from the quotient by the restricted kernel.
* `wordDistortion_finiteKer` and `wordDistortion_finiteKer_iff`
  work in any commuting square with injective horizontal maps and
  surjective vertical maps with finite kernels.
* `wordDistortion_pos_iff`, `GrowthLE.mul_bound_of_pos` and
  `wordDistortion_mul_iff` give the positivity test and the
  one-sided comparison.

The [tests](../GGTTest/Growth/QuotientDistortion.lean) prove the
two values and the failure for a nontrivial finite factor with every
element available as a letter. They also apply the quotient theorem
to a nontrivial image. These are proofs for arbitrary radii.
