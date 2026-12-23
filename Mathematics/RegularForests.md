# How many points can map to each vertex?

[Friedrich Martin Schneider, *About von Neumann's problem for locally compact groups*, proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5)
starts with a map having a prescribed number of preimages. We work with
metric spaces where the sizes of balls of each fixed radius are uniformly
bounded. For every integer $k\ge 2$, the following are equivalent.

- The space satisfies the [doubling condition](Doubling.md).
- There is a fixed-point-free map $f:X\to X$ moving points by a uniformly
  bounded distance, with exactly $k$ preimages for each point.

This characterises nonamenability in
[word metrics of finitely generated groups](../GGT/Amenability/BoundedFibres.lean).
For example, [BS(2,3) admits such a three-to-one map and BS(1,2) does not](../GGTTest/Amenability/BoundedFibres.lean).
The map can choose its move separately at every point.

## Matching without fixed points

In the [metric proof](../GGT/Metric/BoundedFibres.lean) iterate doubling
until every finite $S$ has at least $(k+1)|S|$ points in a fixed neighbourhood.
Removing $S$ leaves at least $k|S|$ candidates. Give every point $k$ copies
and allow each copy to match only a different point within this radius.
Hall's condition holds for every finite set of copies by projecting to $S$.

The [matching lemma](../GGT/Combinatorics/Matching.lean) gives an injection
from the copies to $X$. Restrict it to the first copy and label its images
with the first label. This gives an injection in the opposite direction.
Symmetry of the distance bound ensures the same pairs are allowed in reverse.
Relational Schröder–Bernstein gives a bijection. Invert the bijection and
forget the label to get $f$.

Conversely, two distinct preimages of every point suffice. Preimages of
different points are disjoint, so a finite set has twice as many points in
a bounded neighbourhood. This direction needs no bound on ball sizes.

A fixed-point-free map may have longer cycles. Consequently, simply joining
each point to its image need not give a forest of degree $k+1$.

## Regular spanning forests

[Schneider, Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4)
characterises nonamenability by regular forests. In the metric setting
above, fix any $d\ge 3$. The doubling condition is equivalent to the
existence of a forest on the entire space with exactly $d$ neighbours
at every point and a uniform upper bound on all edge lengths.

For a [connected Schreier graph](../GGT/Amenability/RegularForest.lean)
of a finite generating family, the condition is precisely nonamenability
of the action. An edge in the forest can represent several generator steps.
The theorem does not guarantee a spanning tree or compare distances
in the other direction.

### Keeping one perfect matching per label

The source reroutes arrows along rays. Our [construction](../GGT/Metric/RegularForest.lean)
uses one extra preimage and a two-colouring.

1. Take $d+1$ preimages per point. Delete the arrows leaving periodic
   vertices. Each point has at most one periodic preimage, since the
   map restricts to a bijection on its periodic points.
2. The [remaining graph](../GGT/Combinatorics/ParentForest.lean) is a
   forest. For each surviving arrow $x\to f(x)$, consider all points
   eventually reaching $x$, including $x$ itself. This set excludes $f(x)$
   by nonperiodicity. The arrow is the only edge crossing this cut.
3. At each vertex choose $d$ surviving preimages and give them distinct
   labels. For a fixed label, sending each vertex to that child is injective
   and switches the two colour classes of the forest. Restricting to each
   colour gives injections both ways. Relational Schröder–Bernstein
   selects a [perfect matching](../GGT/Combinatorics/ForestMatching.lean)
   from these edges.
4. Matchings for distinct labels cannot share an edge. A common orientation
   would repeat a label at one child. Opposite orientations would make a
   two-cycle. The union therefore has degree $d$ everywhere and stays acyclic.

### Counting outwards

Conversely, in a forest of finite degrees at least $d$, every finite set $S$
has at least $(d-2)|S|$ outside neighbours. To
[count them](../GGT/Tree/Expansion.lean), extend the forest to a tree on
the same vertices and choose a root. Among the original edges at each
vertex, at most one goes towards the root. The outward neighbours of
different vertices are disjoint. Of at least $(d-1)|S|$ outward neighbours,
at most $|S|$ belong to $S$. For $d\ge 3$ the resulting neighbourhood
doubles $S$ within the common edge bound.

The [degree tests](../GGTTest/Amenability/RegularForest.lean) show that the
integer line is itself a degree-two tree but supports no such degree-three
forest. On BS(2,3) we obtain degree four.

## The geometric von Neumann theorem

[Schneider, Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6)
characterises nonamenability by a free action of the free group $F_2$
through permutations of bounded displacement. On a nonempty space with
uniform ball bounds, this is equivalent to a copy of $F_2$ in the
[wobbling group](../GGT/Metric/TranslationLike.lean) such that every
nonidentity element acts without fixed points. The bound may depend on
the element. The permutations act on the underlying space. They need
not be translations by elements of the original group.

### From four labels to two generators

Two-colour the degree-four forest above. Pair its labels and assign one
pair to each generator. At black vertices follow the first matching in
the pair, and at white vertices follow the second. Interchanging the two
rules gives the inverse permutation because each matching switches colours.

At any vertex the four signed generators now lead to distinct neighbours.
A reduced word never immediately retraces an edge. Rooting a tree at the
starting point, the only step back towards the root would undo the last
letter. Hence a word of positive reduced length cannot fix any vertex.
The [Lean proof](../GGT/FreeGroup/ForestAction.lean) extends the forest to
a tree for this distance argument. Each generator has bounded displacement
in the original metric, so the triangle inequality gives a bound for every
word. The same proof works for any finite rank using two labels per generator.

### Why freeness matters

Conversely, a free action of **any nonamenable group** has no invariant
probability. Indeed, choose an origin in each orbit. Freeness gives unique
group coordinates and an invariant probability would push forward to
one on the group. The [Tarski alternative](Foelner.md) therefore matches
two copies of the space to one by finitely many group elements. Each moves
points a bounded distance. Their maximum displacement gives doubling.

The [formal result](../GGT/Amenability/TranslationLike.lean) uses left
actions. It gives a free action and makes no assertion of transitivity.
The [tests](../GGTTest/Amenability/TranslationLike.lean) exhibit existence
in rank three on BS(2,3), rule out rank two on the ray and check the empty
space. Freeness is vacuous on the empty space but its permutation group is
trivial, which explains the nonemptiness assumption for an embedding.
