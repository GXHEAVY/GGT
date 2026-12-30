# What does the Cayley graph remember about weak order?

**Sources.** [Dyer, §1.3](https://arxiv.org/pdf/1108.5557#page=3)
describes right weak order by length and by inclusion of inversion sets.
[Equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
give the reflection labels and product rule. [Cashen, Definitions 1.2.16 and
1.2.19 and Figure 3](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=102)
give the convention for sides and the list of crossed reflections.
[Ovchinnikov, Theorem 3.4](https://arxiv.org/pdf/0704.0010#page=9) constructs
coordinates from the sides of edges.

Erase the names of the generators on the standard Cayley graph of a
Coxeter system. Keep the identity marked. **The right weak order can
still be read off the graph.** There is no rank or right-angle assumption.

Indeed $x$ is a prefix of $y$ if some shortest route from $1$ to $y$
passes through $x$. This uses just the three distances. It follows
that a graph isomorphism taking identity to identity preserves and
reflects weak order, even between different systems. The theorem
[`weakPrefix_iso_iff`](../GGT/Coxeter/ReflectionSides.lean) requires no
assumption that the map respects multiplication.

## Finding the coordinate of an edge

We can recover more than the order relation. For an oriented edge $uv$
write $S(u,v)$ for the vertices strictly closer to $u$ than to $v$.
Keep each distinct side missing $1$. Cashen calls the side **containing**
the base vertex positive, so we keep the opposite side. Let $R(z)$ be
the set of retained sides containing $z$, as in the
[construction from neighbours](MedianTest.md).

Put the names back for a moment. Write $N(z)$ for the left inversions
of $z$, the reflections $t$ with $\ell(tz)<\ell(z)$. On the right step
from $x$ to $xs$ for a simple reflection $s$, the
[product rule](Walls.md#coxeter-walls) gives

$$
N(x)\mathbin{\triangle}N(xs)=\{xsx^{-1}\}.
$$

Write $t=xsx^{-1}$. The nearer endpoint is the one agreeing with $z$
on membership of $t$. In particular $t$ belongs to $N(z)$ precisely
when $z$ and $1$ are on opposite sides of the edge. This works even
when the step shortens the word. Reversing it exchanges the two sides
and keeps the same separating test.

For each reflection put $H_t=\{z:t\in N(z)\}$. Then

$$
R(z)=\{H_t:t\in N(z)\},\qquad
x\leq_R y\quad\Longleftrightarrow\quad R(x)\subseteq R(y).
$$

Different reflections give different sets. Choose an edge displaying
the first reflection. Its endpoints differ on exactly that label,
so no other label can have the same side. See `reflectionSide_injective`,
`edgeSides_one` and `weakPrefix_iff_edgeSides` in
[ReflectionSides](../GGT/Coxeter/ReflectionSides.lean).
Naming the recovered cut by a group element uses the chosen Coxeter system.

## Does every intersection occur?

No. The [general comparison](../GGT/Metric/WallLabels.lean) works with
any connected graph with exact wall coordinates empty at the root. A label present at $z$
must disappear somewhere on a path to the root. At such an edge its
side is the semicube missing the root. Conversely every retained
semicube comes from the label changed by its defining edge. Testing
membership of each side shows that $R(m)=R(x)\cap R(y)$ holds exactly
when the same equality holds for the original rows.

In type A₂ the two steps $s$ to $st$ and $t$ to $ts$ change the same
reflection $sts=tst$. The rows at $st$ and $ts$ share just that side.
No vertex has only this inversion. A single inversion would come from
a word of length one, whereas $sts$ has length three. Their
[weak meet](CoxeterMedians.md#two-limits) is still $1$.
The [Lean checks](../GGTTest/Coxeter/ReflectionSides.lean) verify the
common crossing, the missing row and the common-prefix calculation.
