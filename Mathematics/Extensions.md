# When does an amenable action give an amenable group?

[Juschenko, Nekrashevych and de la Salle, Proposition 2.3](https://web.ma.utexas.edu/users/juschenko/files/Juschenko-Nekrashevych-Salle.pdf#page=3)
give a sufficient condition. If the action admits an invariant finitely additive
probability on all subsets and every point stabiliser is amenable, then the group
is amenable. [Löh, Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151)
gives the consequence for group extensions.

The stabiliser assumption matters. Every group acts on a singleton with an
invariant probability, including the free group of rank two. The stabiliser
of that point is the whole group.

## Lifting a finite test

The [Følner criterion](Foelner.md) lets us work with finite sets. Given a
finite collection K of group elements containing the identity and an integer
k > 0, choose a finite nonempty set S of points with

    |KS| < (1 + 1/k) |S|.

Partition S by orbit. Translates stay inside their original orbits, so the
counts on each side add up separately. At least one piece satisfies the same
strict inequality. Keep that piece and choose a point x in its orbit. Another
test may require a different orbit.

For each point y in this orbit choose a representative r(y) sending x to y.
Writing g r(y) = r(gy) c(g,y) gives a correction c(g,y) fixing x. Only finitely
many corrections occur for g in K and y in S. Call this set L. In the
stabiliser choose a finite nonempty T with |LT| < (1 + 1/k) |T|.

Now take U to consist of the products r(y)t for y in S and t in T. Applying
a product to x recovers y, and cancellation then recovers t. So |U| = |S||T|.
Every element of KU has a representative indexed by KS and a correction in LT.
It follows that

    |KU| ≤ |KS||LT| < (1 + 1/k)² |U|.

Taking k = 3(n+1) makes the external boundary smaller than |U|/(n+1).
[`FoelnerCondition.of_stabilizers`](../GGT/Amenability/Stabilizers.lean)
implements this proof for arbitrary actions.

## Kernel and quotient

For a homomorphism f from G to H, let G act by left translation through f.
If H is amenable the action is amenable. Each stabiliser is precisely the
kernel of f. Thus an amenable kernel suffices. When f is onto, amenability
of G also gives amenability of H by pushing forward an invariant probability.
The kernel inherits amenability as a subgroup.

[`extension_iff`, `quotient_iff` and `prod_iff`](../GGT/Amenability/Extensions.lean)
give the tests for surjections, normal subgroups and direct products.
For the [Heisenberg group](Heisenberg.md) the centre and quotient are ℤ
and ℤ². The [application](../GGT/Examples/HeisenbergAmenability.lean) uses
the integer line twice to get the plane and once more for the kernel.
It works independently of the growth calculation.

## Which groups does this cover?

[Juschenko, Theorem 0.0.2](https://web.ma.utexas.edu/users/juschenko/files/Lecture3.pdf#page=2)
places solvable groups in the class of elementary amenable groups. We prove
the amenability consequence directly with Mathlib's derived series.

A test only uses the finitely many elements of K. It can be performed in any
amenable subgroup containing K, because neither the test set nor its translates
leave that subgroup. This [local criterion](../GGT/Amenability/Local.lean)
shows that a directed union of amenable subgroups is amenable. It also lets
us test amenability on finitely generated subgroups. In an abelian group these
all have [polynomial growth](FiniteIndexGrowth.md), so the whole group is
amenable. This includes the additive rationals.

The quotient by the commutator subgroup is abelian. By the extension theorem,
passing to the commutator subgroup therefore preserves and reflects amenability.
Iterate this along the derived series. A solvable group's series reaches the
trivial group, giving [`of_solvable`](../GGT/Amenability/Solvable.lean).
Mathlib proves that nilpotent groups are solvable. For a finite-index subgroup
we can pass first to its normal core, which still has finite index. The quotient
is finite and admits the whole group as a Følner set. This proves the
virtually solvable case, too.

In the [Heisenberg group](../GGT/Examples/HeisenbergNilpotent.lean) every
commutator is central and [a,b] generates the centre. Thus the projection
to ℤ² is the abelianisation. The upper central series reaches the whole group
at step two. It cannot do so at step one since a does not commute with b.
The [tests](../GGTTest/Amenability/Solvable.lean) recover amenability via
nilpotence as well as checking the rationals and a finite-index application.
