# When does an orbit capture the whole space?

**Source.** Clara Löh, [Definitions 4.3.1 and 4.3.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=106)
and [Proposition 4.4.1 and Corollary 4.4.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111),
give the interval definitions, subdivision argument and deduction from
properness and cocompactness.

## A finite generating set from overlaps

Let a group $G$ act by isometries on a nonempty metric space $X$. Suppose a
bounded set $B$ has translates covering $X$. Fix positive $c,b$ and assume
that every pair of points can be joined by a map from a closed real interval
satisfying

$$
|s-t|/c-b \le d(\gamma(s),\gamma(t)) \le c|s-t|+b.
$$

The constants are uniform. The map need not be continuous. Enlarge $B$ to the
points within $2b$ of some member of $B$, including equality. Let $S$ consist
of the elements carrying some point of this enlargement back into it. If $S$
is finite, it generates $G$ and every orbit map is a quasi-isometry for the
word metric of $S$.

Choose $o$ in $B$ and join it to $g o$. On an interval of length $L$,
[choose steps](../GGT/Metric/Geodesic.lean) of size $b/c$ and clip the last
parameter to the endpoint. We use $\lfloor Lc/b\rfloor+1$ steps. This allows
a final repeated point and leaves room to choose distinct translating
elements at the ends even when $g$ fixes $o$.

Consecutive images are at most $2b$ apart. Choose translates containing them,
starting with $B$ and ending with $gB$. Successive translating elements differ
by a member of $S$. Thus the number of steps bounds word length. The lower
interval estimate bounds $L$ by $c(d(o,go)+b)$, so this word length bound
is affine in orbit distance.

Conversely, each signed generator moves $o$ a bounded distance because there
are finitely many. The triangle inequality gives the linear upper estimate.
The diameter of $B$ bounds how far any point is from the orbit. Changing
$o$ to another point moves the orbit map a uniformly bounded distance.
See [the metric proof](../GGT/GroupAction/MetricSvarcMilnor.lean).

## Proper cocompact actions

In a geodesic space use isometric intervals and take $c=b=1$. If the orbit
space is compact, the images of increasing open balls about one point form
an open cover. One ball suffices. Its enlargement is bounded, hence has
compact closure when closed balls are compact. Proper discontinuity makes
the overlap set of this closure finite. Mathlib tests two compact sets at a
time, equivalent to testing a single compact set by taking their union.

The [topological theorem](../GGT/GroupAction/ProperSvarcMilnor.lean) gives
finite generation and the conclusion for every finite generating family.
For example, integer translations of the real line have a compact interval
of representatives and only finitely many translates of a bounded interval
meet it. The orbit is a shifted integer lattice. The [Lean checks](../GGTTest/Metric/SvarcMilnor.lean)
verify geodesicity of the real line and apply both general results. The
[graph theorem](PeriodicGraphs.md) works separately with shortest walks.
