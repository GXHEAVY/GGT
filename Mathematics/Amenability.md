# Why does slow growth give an invariant probability?

**Source.** Tim Riley's [*What is amenability?*](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8)
(2009), in the section “Amenability and growth”, gives the argument for word balls.
We apply the same estimate to balls in a group action, even when it has several orbits.

**Related result.** Toshiaki Adachi, [*A note on the Følner condition for amenability*](https://doi.org/10.1017/S0027763000004542),
Nagoya Mathematical Journal 131 (1993), Proposition 5, proves a stronger result
for selected word balls. We do not formalise Adachi's additional thickness condition.

## The integer line

For the interval example, see [*Dynamics of Group Actions*, Lecture 2, Example 3.2](https://u.math.biu.ac.il/~solomyb/TEACH/17/GrAct/Lec2.pdf#page=5)
in dimension one.

On the integer line, the points within $r$ unit steps of zero form the interval
$[-r,r]$. Translating it one step to the right removes one point and adds one.
The fraction of the interval affected, counting both changes, is $2/(2r+1)$.
It tends to zero. This suggests a way to average over an infinite set using
finite pieces that become almost invariant under translation.

## The group theorem

A finitely generated group of subexponential word growth
admits a left-invariant finitely additive probability on all its subsets.
This is the sense of amenability used here.

For a set $X$ with a left action of $G$, such a probability assigns each subset
a nonnegative weight. The whole set has weight one, disjoint pairs have additive
weights, and $m(gA)=m(A)$ for every $g$ and $A$. Finite additivity matters even
for the integers. All singletons must have the same weight, hence weight zero.
Countable additivity would then force the whole line to have weight zero.

## The argument for an action

Fix a finite generating family. Write $B_r$ for the [Schreier ball](SchreierBalls.md)
about one point $x$, allowing inverse moves, and put $v(r)=|B_r|$. Suppose that
for each real $c>1$ we have $v(r)/c^r \to 0$. Lean also proves the equivalent
formulation that $v(r)<c^r$ eventually for each such $c$.

**Choose radii with small outer layers.** For any $c>1$, there are arbitrarily
large $r$ with $v(r+1)<c\,v(r)$. Otherwise the positive sequence $v(r)/c^r$
would eventually be nondecreasing and could never tend to zero. Taking $c$
successively closer to one gives strictly increasing radii $r_j$ along which

$$
\frac{v(r_j+1)-v(r_j)}{v(r_j)} \longrightarrow 0.
$$

**Check the generators.** For a generator $s$, every point of $sB_r$ lies in
$B_{r+1}$. At most $v(r+1)-v(r)$ new points appear. As $s$ acts bijectively,
the same number disappear. The symmetric difference counts both, so

$$
|sB_r \mathbin{\triangle} B_r| \le 2\big(v(r+1)-v(r)\big).
$$

**Pass to the whole group.** Inverting a move preserves the size of the symmetric
difference. For a product of two moves, insert the intermediate translate and
bound the change by the sum of the two changes. It follows that for each fixed
$g$ the relative symmetric difference tends to zero along the same sequence of
balls. This is the Følner condition. The proof selects a subsequence and makes
no claim about convergence along every radius.

Mathlib's [Følner theorem](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/MeasureTheory/Group/FoelnerFilter.lean)
takes an ultrafilter limit of the fractions of these balls occupied by a set.
The result is an invariant finitely additive probability on $X$.

**Which action matters?** A single slowly growing orbit suffices for this
conclusion about $X$. For example, any group acting on a singleton has such a
probability. To obtain the group theorem, take $X=G$ with left multiplication
and centre the balls at the identity. Then the balls are exactly the word balls.

## Reusing the proofs

| Question | Lean declaration |
| --- | --- |
| Does a polynomial upper bound suffice? | [`HasSubexponentialGrowth.of_polynomial_bound`](../GGT/Growth/Subexponential.lean) |
| Can I check just the generators? | [`Group.Generators.isFoelner_of_generators`](../GGT/Amenability/Generators.lean) |
| Which balls form a Følner sequence? | [`Group.Generators.exists_isFoelner_schreierBall`](../GGT/Amenability/SchreierBall.lean) |
| What follows for an action? | [`Group.Generators.amenableAction_of_subexponential_growth`](../GGT/Amenability/SchreierBall.lean) |
| What follows for a group? | [`Group.Generators.amenable_of_subexponential_growth`](../GGT/Amenability/SchreierBall.lean) |

The [integer calculation](../GGT/Growth/Integers.lean) proves the interval description
and the count $2r+1$ for all radii. The bound $2r+1\le 3r$ for $r\ge 1$ suffices
to prove subexponential growth, which survives a [change of generators](ChangeGenerators.md).
The [application to translations](../GGT/Amenability/Integers.lean) proves that
an invariant probability exists. It gives no algorithm for assigning a weight
to an arbitrary subset of the integers.
