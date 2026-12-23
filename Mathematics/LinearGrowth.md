# What do small spheres tell us about the group?

[Tointon and Yadin, Theorem 1.2](https://arxiv.org/pdf/1608.03727#page=1)
prove that an infinite finitely generated group with linear growth has an
infinite cyclic subgroup of finite index. We use their observation about
small spheres and the [almost invariant set criterion](Ends.md#testing-one-end-with-subsets) for ends.
The argument below avoids developing the theory of horofunctions.

Fix a finite generating family. Let B(r) be the ball about the identity
and S(r) the sphere of words of minimum length r. In the infinite case each
sphere is nonempty, since we can take a prefix of a sufficiently long geodesic.

## A linear bound along a sequence

Suppose |B(r)| ≤ Cr for arbitrarily large r, with C fixed. There must be
arbitrarily large r with |S(r+1)| ≤ C. Otherwise every sufficiently late
step increases the ball count by at least C+1, eventually violating the
bound. [`small_spheres_of_linear`](../GGT/Growth/WordSphere.lean) makes
this counting argument precise.

## A cut with two infinite sides

Choose such radii tending to infinity. For each radius r take a geodesic
of length 2r starting at the identity. Translate its midpoint to the identity,
moving B(r) with it. Along the translated segment, walking m steps from the
midpoint towards the start stays in the translated ball. Walking m steps
towards the far end leaves it. This works for every 1 ≤ m ≤ r.

Take a limit of the translated balls by a nonprincipal ultrafilter on the
indices. A point belongs to the limit if the indices where it belongs to
the translated ball form a set in the ultrafilter. Two observations matter.

* Each fixed sphere S(m), m > 0, is finite. Among its finitely many possible
  witnesses, at least one remains inside in the limit and one remains outside.
  Both the limit set and its complement are infinite.
* The translated outer spheres have size at most C, and so does their limit.
  Otherwise C+1 distinct points would occur together in one outer sphere.
  A single generator step that crosses the cut must have its outside endpoint
  in this finite set. Chaining steps gives almost invariance under every
  right translation.

Thus [`not_oneEnded_of_small_spheres`](../GGT/Ends/SmallSpheres.lean)
rules out one end. The original balls also have external boundary of size
at most C along this sequence while their volumes tend to infinity. By the
[expansion criterion](Doubling.md) the group is amenable. With more than
one end, this forces [exactly two](TwoEnds.md).

## Reading off the number of ends

[`linear_iff_infinite_virtuallyCyclic`](../GGT/Growth/Linear.lean)
uses the finite-index copy of ℤ to recover the linear bounds in reverse.
In the library a polynomial degree means both upper and lower bounds by
constant multiples of the given power for every positive integer radius.

| Known degree | Consequence |
| --- | --- |
| 0 | The group is finite. |
| 1 | The group has exactly two ends. |
| Greater than 1 | The group has exactly one end. |

For the last row, polynomial growth gives amenability. Two ends would force
degree one, contradicting uniqueness of the degree. The [Lean examples](../GGTTest/Growth/Linear.lean)
apply this to the [Heisenberg group](Heisenberg.md) in any finite generators.
They also show that its sphere sizes tend to infinity, a consequence valid for
every infinite finitely generated group that is not virtually cyclic.
