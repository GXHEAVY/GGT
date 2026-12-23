# How far is the way out of a word ball?

[Jörg Lehnert, *Some remarks on depth of dead ends in groups*, pp. 1–4](https://arxiv.org/pdf/math/0703636#page=2)
recalls Bogopol’skiĭ’s hyperbolic group theorem and proves the bound for
groups with multiple ends in Theorem 2. We give explicit bounds in both cases.

Fix finite generators of an infinite group. Write $|x|$ for word length.
Starting at $x$, how many steps does it take to reach a point of length
strictly greater than $|x|$? The first such distance always exists. Balls
are finite, so some point lies outside and we can take a shortest exit.

We count the step reaching the exterior. Lehnert counts the largest radius
around $x$ still contained in the original closed ball. Our answer is one
larger. A dead end has first escape distance at least two. In a finite group,
a point of maximum length has no exit at all.

## A bound from four points

Assume the Gromov product inequality holds with error $\delta$ on vertices.
Choose an integer $R>2\delta$. Take a shortest segment of length $2R$ and
translate its midpoint to $x$. Call its endpoints $u$ and $v$. The
[four-point inequality](Hyperbolicity.md) gives

$$
|x| + 2R \le \max(|u|+R,|v|+R) + 2\delta.
$$

Thus one endpoint lies outside the ball. This works for every such $R$.
In a tree we may take $R=1$.

See [escape_of_bound and uniformEscape_of_wordHyperbolic](../GGT/Metric/UniformEscape.lean).
The constant depends on the chosen word metric.

## A bound from a finite cut

In a connected locally finite graph, fix a vertex $o$. Suppose a finite
set inside the ball of radius $r$ about $o$ separates two infinite components.
For **any** centre $x$, we can leave the closed ball of radius $d(x,o)$
about $x$ in at most $2r+1$ steps from $o$.

Choose an infinite component missing $x$. Take a vertex $z$ in it more
than $2r$ from $o$. A shortest path from $x$ to $z$ meets the cut at
some $p$. Continue $r+1$ steps from $p$ along this path to $y$. There
is room because $d(p,o)\le r$. Then

$$
d(o,y)\le r+(r+1),\qquad d(x,y)=d(x,p)+r+1>d(x,o).
$$

Distinct ends supply such a cut. In the Cayley graph put $o=1$ and
$x=g^{-1}$. Left translation by $g$ turns the move from $1$ to $y$ into
a move from $g$ to $gy$ with $|gy|>|g|$.

See [escape_of_cut and uniformEscape_of_multiple_ends](../GGT/Ends/UniformEscape.lean).

## An application in two directions

The [lamplighter configurations](Lamplighter.md#exact-word-length) with
all lamps in $[-n,n]$ lit and cursor zero have first exit distance $2n+1$.
So this group has one end and cannot be word hyperbolic. These proofs use
neither the growth calculation nor the classification of its torsion.
A single choice of generators suffices to get both conclusions.

[The application](../GGTTest/Examples/LampEscape.lean) uses the following interface.

```lean
import GGT.Ends.UniformEscape

example {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
    (h : P.HasUnboundedDepth) : Group.OneEnded G ∧ ¬Group.WordHyperbolic G :=
  ⟨h.oneEnded, h.not_wordHyperbolic⟩
```

## Finitely many dead ends in abelian groups

[Lehnert, Theorem 1 and Lemma 4](https://arxiv.org/pdf/math/0703636#page=4)
give a stronger conclusion for an abelian group with any fixed finite
generating family. Only finitely many elements are dead ends.

For each dead end choose a shortest word and count how often each signed
letter occurs. If one vector of counts is at most another in every
coordinate, commutativity allows us to rearrange the longer word so
that it starts with the shorter one. A rearrangement preserves both the
element and the length, so the new word is still shortest. One more letter
would increase distance from the identity, which is impossible at a dead
end. The two words must therefore represent the same element.

Dickson’s lemma says any infinite sequence of such vectors contains an
earlier vector bounded by a later one. This excludes an infinite sequence
of distinct dead ends. When the group is infinite the dead ends all lie
in some ball of radius $r$. Walk from each of them via the identity to
a point of length $r+1$. This costs at most $2r+1$ steps. Every other
point has an immediate exit. The argument gives existence of a bound
without computing $r$ from the generators.

See [finite_deadEnds and uniformEscape_of_commGroup](../GGT/Metric/AbelianDeadEnds.lean).

### Two steps on the line

[Šunić, Theorem 2(ii)](https://arxiv.org/pdf/math/0612271#page=3)
specialises to exactly two dead ends for the integers with generators
2 and 3. The radius-one ball misses $1$ and $-1$ but contains every
other integer from $-3$ to $3$. At radius two we get the whole interval
$[-6,6]$, and translating by $\pm3$ keeps the intervals full thereafter.
So the length of $z$ is $\lceil |z|/3\rceil$ except at $\pm1$, where it is two.

From $1$ the next positions are $-2,-1,3,4$. All have length at most
two. Two steps of size three reach $7$, of length three. Reflection gives
the other dead end. From every other integer a step of size three away
from zero increases length.

[The formula and proofs](../GGT/Examples/IntegerDeadEnds.lean) cover
this pair of generators. Šunić treats arbitrary coprime pairs. The
[tests](../GGTTest/Examples/IntegerDeadEnds.lean) evaluate the cost
function and check the exact set of dead ends.
