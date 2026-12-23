# Counting vertices the orbit misses

**Sources.** Clara Löh, *Geometric Group Theory*,
[Definition 4.2.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
relates word metrics to Cayley graphs.
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
is the metric Švarc–Milnor lemma. We prove the graph case by following shortest
walks, then apply the [growth comparison](QuasiIsometry.md) to vertex counts.

## One graph, two orbits

Join consecutive integers by edges. Let the integer $k$ act by adding $2k$.
The orbit of zero misses every odd vertex. Still, every vertex is at most
one edge away from an even one.

| Within two steps of zero | Vertices |
| --- | --- |
| Unit edges of the line | $-2,-1,0,1,2$ |
| Moves of the action by even translations with generator $1$ | $-4,-2,0,2,4$ |

These sets have the same size and different members. The line is connected.
In the action graph, zero and one are in different components and their
extended distance is infinite. The [example](../GGT/Examples/PeriodicLine.lean)
proves there are exactly two orbits and obtains linear growth of the whole line
from the action. The independent interval computation gives $2r+1$ vertices.

## The graph theorem

Let $G$ act by automorphisms of a connected locally finite graph. Choose a
vertex $o$ with finite stabiliser and suppose there are finitely many vertex
orbits. Then $G$ is finitely generated. For every finite generating family
the orbit map $g\mapsto go$ is a quasi-isometry from the word metric to the
vertex metric. In particular, if $G=\mathbb Z^d$, the number of vertices within
$r$ edges of $o$ grows like $r^d$. The theorem applies at any centre with
finite stabiliser.

**Why the orbit comes close to every vertex.** Choose one representative per
vertex orbit and let $R$ bound their distances to $o$. Translating a representative
and $o$ together shows that every vertex is within $R$ of the orbit of $o$.

**Where the generators come from.** Take all $s$ with $d(so,o)\le 2R+1$.
The ball is finite by local finiteness. The elements sending $o$ to any one
vertex form either an empty set or a coset of the stabiliser. This makes the
generating family finite.

Follow a shortest walk from $o$ to $go$. Choose an orbit point within $R$ of
each vertex. Consecutive choices $ho,ko$ are at most $R+1+R$ apart, so
$h^{-1}k$ is in the family. Multiplying these steps recovers $g$, allowing
one extra move at the start. This matters for a nonidentity element fixing $o$.
Writing $|g|$ for length in the new family gives

$$
|g|\le d(go,o)+1,\qquad d(go,o)\le (2R+1)|g|.
$$

The second inequality follows by adding the displacements of letters.
Changing generators gives the claim for any finite generating family.

**Why this counts all vertices.** A ball of radius $r$ about any vertex lies
in a ball of radius $r+R$ about a nearby orbit point. Translating the latter
back to $o$ bounds its size independently of the original centre. This is
the uniform bound needed when counting along a quasi-inverse defined on the
entire vertex set. The result controls ball growth. Exact sphere counts need
additional information about the graph.

## Conventions and Lean declarations

[Vorobets, §4](https://arxiv.org/pdf/1112.4574#page=10) describes paths in actions.
For the left regular action, the length from $x$ to $y$ is the length of
$yx^{-1}$. Mathlib’s Cayley graph uses right steps, giving the length of
$x^{-1}y$. Inversion identifies the two graphs. Loops and repeated edges can
be removed without changing shortest distances. Our balls are closed, so
radius $r$ corresponds to Mathlib’s open graph ball of radius $r+1$.

| Question | Lean declaration |
| --- | --- |
| How do action paths compare with graph distance? | [`Group.Generators.mem_schreierBall_iff_edist_le`](../GGT/GroupAction/SchreierMetric.lean) |
| What is the distance in a Cayley graph? | [`Group.Generators.mulCayley_dist`](../GGT/GroupAction/SchreierMetric.lean) |
| Why are the generators finite? | [`SimpleGraph.Connected.finite_displacement`](../GGT/GroupAction/GraphOrbit.lean) |
| What if no generators were given? | [`SimpleGraph.InvariantUnder.fg`](../GGT/GroupAction/SvarcMilnor.lean) |
| Is the orbit map a quasi-isometry? | [`SimpleGraph.InvariantUnder.svarc_milnor`](../GGT/GroupAction/SvarcMilnor.lean) |
| How fast does a periodic graph grow? | [`SimpleGraph.polynomialGrowth_of_lattice_action`](../GGT/Growth/Graph.lean) |
