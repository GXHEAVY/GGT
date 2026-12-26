# Comparing growth on real radii

**Source.** Clara Löh, [Definition 5.2.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137)
and [Definition 5.2.5 and Corollary 5.2.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140),
give the comparison, the three classes and quasi-isometry invariance.

## What does the class remember?

Use nondecreasing functions from the nonnegative reals to the nonnegative
reals. We say $g$ **quasi-dominates** $f$ and write $f\preceq g$
(Löh writes $f\prec g$) if some $a,b>0$ satisfy

$$
f(r)\le a\,g(ar+b)+b
$$

for every nonnegative radius. Composing two estimates multiplies their
scale factors. A common additive constant large enough for both the argument
and the value works by monotonicity. Mutual quasi-domination is therefore
an equivalence relation called **quasi-equivalence**.
[GrowthType](../GGT/Growth/General.lean) uses Mathlib’s
quotient of a preorder to obtain a partial order on classes.

The growth function of a group counts word balls at the integer part of
the radius. The [step comparison](../GGT/Growth/Comparison.lean) shows that
the integer comparison gives exactly the order between these classes.
Changing finite generating families gives mutual domination, so
[Group.growthType](../GGT/Growth/Type.lean) is independent of the choice.
A quasi-isometry preserves it by [counting fibres](QuasiIsometry.md#counting-with-collisions).

## Three growth classes

* Exponential means equality with the class of $r\mapsto e^r$.
* Polynomial means domination by $r\mapsto r^a$ for some nonnegative real
  $a$. An integer exponent at least $a$ also suffices. First shift the input
  by one, since increasing the exponent can decrease the value below one.
* Intermediate means that neither of these conditions holds.

For the [first Grigorchuk group](Grigorchuk.md) we have stronger estimates.
An eventual strict lower bound against every constant multiple of every
integer power rules out polynomial growth. To exclude the exponential class,
round $e^n$ down and add one. This sequence dominates $e^n$, and its step
extension is dominated by the real exponential in the affine comparison.
If the group had exponential type, its subexponential bound would transfer
to that sequence, a contradiction. The [application](../GGTTest/Growth/Type.lean)
uses this implication only.

## Why the lattice has type $r^n$

[Löh and Uschold, sheet 10, exercise 1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=224)
asks for every natural rank. Using all simultaneous unit steps on the lattice
gives cubes. At integer radius $m$, the ball has $(2m+1)^n$ points, between
$m^n$ and $3^n m^n$ for $m\ge1$. In rank two the first three counts are
$1,9,25$. In rank zero every ball is a singleton and the degree-zero monomial
is constant one, including at zero.

Rounding down cannot increase the monomial. Conversely, rounding down after
adding one to the radius gives at least the original radius. The
[checked solution](../GGTTest/Exercises/LatticeGrowth.lean) combines this
comparison with the [cube estimates](../GGT/Growth/Lattice.lean).
