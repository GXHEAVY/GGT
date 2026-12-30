# Which walls must a projection cross?

**Sources.** [Behrstock, Hagen and Sisto, §2.1, p. 1743](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=13)
and [Petyt and Zalloum, p. 9, before Lemma 2.1](https://arxiv.org/pdf/2404.12057#page=9)
describe gates by separating hyperplanes in a CAT(0) cube complex.
[Cashen, Proposition 1.3.21](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185)
gives gate existence for convex subgraphs of median graphs.

Suppose a connected simple graph has [exact wall coordinates](Walls.md)
$W$. Moving from $x$ to $y$ takes as many steps as there are labels
on which their rows differ. For a set $S$ of possible destinations,
a label is **forced** if reaching any vertex in $S$ requires changing
that label. Write $F(x,S)$ for the set of forced labels.

For a vertex $a$ **in** $S$, we have

$$
a\text{ is a gate of }x\text{ in }S
\quad\Longleftrightarrow\quad
W(x)\mathbin{\triangle} W(a)=F(x,S).
$$

Indeed, for each $b$ in $S$ there must be a shortest route from $x$
to $b$ through $a$. This is precisely the [gate condition](Gates.md).
The legs to and from $a$ cannot share a changed bit. Thus every
bit changed on the first leg is forced. Conversely, a forced bit changes
on the first leg because $a$ belongs to $S$, and can never change on the
second. If only forced bits change on the first leg, both legs together
give a shortest route.

The [Lean criterion](../GGT/Metric/GateWalls.lean) works for any target,
including a set where other starting points lack gates. A gate keeps
the current value of a bit if **some** destination has that value.
Different bits may use different witnesses. The distance to a gate
equals the number of forced labels.

## A nearest point can cost an extra step

Number the vertices of an eight-cycle from 0 to 7. The arc from 0
through 1 and 2 to 3 is convex. From 5 the distances to these vertices
are 3, 4, 3 and 2. The unique nearest point is 3, but the route via 3
to 0 costs five steps. The other way round costs three.

The [eight-cycle calculation](../GGT/Examples/GateCycle.lean) verifies
all 64 ordered distances against breadth-first layers. The labels
changed from 5 to 3 are 0 and 3. Only label 3 separates 5 from the
whole arc. No vertex of the arc is a gate for 5. Unique nearest points
alone would therefore give the wrong wall count.

## When does the dual add no vertices?

[Nica, Corollary 4.10](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10)
recovers a discrete median algebra. Compare
[Cashen, proof of Proposition 1.3.36, pp. 194–195](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=194)
for the graph of halfspace choices satisfying the descending chain condition.
Here we use the [dual graph](WallDual.md) of an arbitrary exact wall map
on a connected graph. Its vertices choose sides meeting pairwise and
differ on finitely many labels from a fixed original row. The original
vertices map to their own rows.

**This map is onto if and only if the original graph is median.**
To see the forward implication, the dual has medians and the map
preserves distances. For the reverse implication assume the original graph is median.
Suppose one consistent
choice differs from the row of $x$ only at label $i$. Take the gate of
$x$ in the newly chosen side. That side is nonempty and convex. Each
other requested value already occurs there by pairwise consistency.
The gate keeps all those values and changes $i$. Thus it realizes the
new choice. Every dual vertex can be reached by a finite walk from
the base row, so induction along the walk proves surjectivity.
See `principal_flip`, `surjective_iff` and the graph isomorphism
`principalIso` in [DualGates](../GGT/Metric/DualGates.lean).

The finite-change restriction matters even on the [integer line](../GGT/Examples/LineOrientation.lean).
Use the [unit edges](PeriodicGraphs.md#one-graph-two-orbits), so consecutive
integers are neighbours even though they occupy different translation orbits.
At every integer $i$ choose the tail of all integers strictly greater
than $i$. Every pair of tails meets. No integer belongs to them all.
These choices differ infinitely often from the row of any vertex.

The [tests](../GGTTest/Metric/GateWalls.lean) include trees, the
[canonical coordinates](MedianTest.md) of a median graph, failure of
surjectivity for the six-cycle, the forward tails and the eight-cycle distances.
