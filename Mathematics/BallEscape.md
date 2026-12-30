# When does every bounded displacement fix a vertex end?

**Sources.** Bürger and Kurkofka, [Part I, Lemma 2.6](https://arxiv.org/pdf/2004.00594#page=6),
credit Carmesin with the following fact. If a connected subgraph has
an undominated end in its closure, it contains a ray representing that
end. Compare Krön's [definition of a metric ray](https://arxiv.org/pdf/math/0010033#page=9).
We test an entire component selected by the end.

## A one-step test

Fix a [vertex end](Ends.md) $e$ in a connected graph. Say that a
vertex map fixes $e$ if for each finite deletion $K$ some component
selected by $e$ after a finite deletion $L$ maps into the component
selected after $K$. The following conditions are equivalent.

1. No vertex [dominates](Undominated.md) $e$.
2. For each radius, some component selected by $e$ after a finite
   deletion misses the whole closed ball about a fixed basepoint.
3. Every self-map moving vertices a uniformly bounded distance fixes $e$.
4. Every self-map moving vertices at most one step fixes $e$.

The quantifier includes arbitrary functions on vertices. The bound
in the third condition can depend on the function.

**Why a ball can be avoided.** The cited lemma gives a short argument.
Choose a breadth-first spanning tree of the ball by assigning to
each vertex other than the centre a parent one step closer to the
centre. It has bounded height, so contains no ray. Its vertex set
therefore cannot approach an undominated end.

Our Lean proof uses only finite separators. We induct on the radius
simultaneously for every centre. Radius zero needs just the deletion
of the centre. Suppose a ball of radius $n+1$ about $v$ approaches
$e$. Since $v$ does not dominate $e$, some finite deletion $K$
spares $v$ but leaves it outside the chosen component. Enlarge any
other deletion by $K$ and take a point $x$ of the ball in the
remaining chosen component. A shortest path from $x$ to $v$ must
cross $K$ before its last vertex. Thus $x$ is within $n$ steps of
some point of $K$. One of these finitely many smaller balls must
approach $e$, contradicting induction. Conversely, the neighbours
of a dominating vertex approach $e$ and lie in a bounded ball.

**Why bounded moves suffice.** Enclose a target deletion in a ball,
then increase the radius by the displacement bound. Choose a
component missing that larger ball and include the target deletion
in the source deletion as well. A shortest path from each remaining
point of the chosen component to its image avoids the target deletion.
This proves the third condition and hence the fourth. Conversely,
if $v$ dominates $e$, send every neighbour of $v$ to $v$ and fix the
other vertices. The fibre over $v$ approaches $e$, so deleting $v$
in the target refutes preservation.

## Comparison with directions outside balls

For an undominated end we can choose a component outside each ball
which contains some entire finite-cut component selected by $e$.
Indeed, take the component containing a selection missing the ball.
Any two finite-cut selections meet. Thus the resulting choices are
nested and define a [ball direction](BallEnd.md) above $e$.

Every other ball direction above $e$ agrees with this one at every
radius. Its sufficiently far selections must lie inside the same
finite-cut component. This proves uniqueness. **Uniqueness alone is
weaker** than the four conditions. See the
[product of the grid and a star](StarBall.md).

## Lean results

In [BallEscape](../GGT/Ends/BallEscape.lean) see
`SimpleGraph.EscapesBalls`, `Connected.escapesBalls_iff_undominated`,
`Connected.undominated_iff_bounded` and `Connected.undominated_iff_one`.
The extra containment condition is `BallEnd.Tracks`.
Use `BallEnd.exists_tracks_iff` and `BallEnd.unique_of_escapesBalls`.
The [tests](../GGTTest/Ends/BallEnd.lean) also compare the one-step
test with approximation by sectors in median graphs.
