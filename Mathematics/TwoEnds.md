# Which groups have two ends?

[Behrstock, *Geometric Group Theory: An Introduction*, Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8)
characterises groups with two ends. We use the same idea of moving a
separating set to one side. To obtain finite index we count cosets directly.

**A finitely generated group has two ends if and only if it is infinite
and virtually cyclic.** Here virtually cyclic means that some cyclic
subgroup has finite index. A finite group satisfies this condition too,
but its Cayley graph has no ends.

For example, a free product of two groups of order two acts on its
Bass–Serre line with finite stabilisers. The group has two ends, so the
theorem gives a cyclic subgroup of finite index. The
[example](../GGTTest/Ends/TwoEnded.lean) also checks the finite exception.

## A cut and a translate

Suppose the Cayley graph has exactly two ends. Delete a nonempty finite
set $K$ that separates them. Write $A,B$ for the two infinite components
left over. Other components may occur, but together they are finite. This
uses local finiteness and the fact that every infinite component of a
finite complement [carries an end](Ends.md).

[Move a copy of $K$](../GGT/Ends/TwoComponents.lean) deep into $A$,
leaving $K$ in a single component of the complement of that copy.
At least one of the translated components misses $K$. It lies strictly
inside $A$ since it touches the translated cut and omits its vertices.
Repeat the argument inside $B$. Either one move already sends a component
strictly inside itself, or the two moves exchange sides and their
composition works. Renaming the sides if necessary, we have
$$gA \subsetneq A.$$

The gap $T=A\setminus gA$ is finite. After deleting both $K$ and $gK$,
one end selects a component inside $gA$ and the other selects a component
inside $B$. Both miss $T$, leaving only finitely many vertices for it.

## The gap counts cosets

Pick $y\in T$. Then $g^n y\in A$ precisely for $n\geq 0$. In particular
$g$ has infinite order. For any $x$, the point $g^n x$ is obtained from
$g^n y$ by right multiplication by the fixed element $y^{-1}x$. Only
finitely many starting vertices can cross the cut under this move. To
see this, translate a fixed finite walk and count the translates meeting
$K$. Thus $g^n x$ is outside $A$ for sufficiently negative $n$ and inside
for sufficiently positive $n$.

Nesting means that the orbit stays inside once it enters. The first
point inside lies in $T$, and it is the only such point of the orbit in
$T$. So each right coset of $\langle g\rangle$ meets $T$ exactly once.
The [index formula](../GGT/Ends/Nested.lean) gives
$$[G:\langle g\rangle]=|T|.$$
For the unit-step line, $A$ can be the positive integers. Translation by
three leaves the gap $\{1,2,3\}$, one representative of each residue class.

Conversely, a finite-index cyclic subgroup in an infinite group is
infinite cyclic. Its unit-step graph is a geodesic line, and
[finite-index invariance](../GGT/Ends/VirtuallyCyclic.lean) transfers the
two ends to the whole group.

Use [`Group.Generators.card_ends_eq_two_iff`](../GGT/Ends/TwoEnded.lean)
with any finite generating family. In combination with
[the trichotomy](Ends.md#how-many-ends-can-there-be), a group with multiple
ends that is not virtually cyclic has uncountably many ends. We do not
construct a quotient by a finite normal subgroup here.
