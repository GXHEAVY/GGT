# Can we recover wall coordinates from the graph alone?

**Sources.** [Ovchinnikov, Theorem 3.4, pp. 9–10](https://arxiv.org/pdf/0704.0010#page=9)
characterizes partial cubes. The proof of (iii) ⇒ (i) uses one side
of each cut as a coordinate. [Cashen, Proposition 1.3.38 and Corollary 1.3.39,
p. 191](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
give the wall description of median graphs.

Yes. Given a finite simple graph by its neighbour lists and a vertex $o$,
we can decide two different questions.

* Does the graph admit an isometric embedding in a hypercube?
* Is it a median graph, with exactly one common vertex of the three
  pairwise intervals for every triple?

The six-cycle separates the questions. It fits in the three-cube, but
the majority of three alternate vertices would be a missing corner.
The [dual construction](WallDual.md) supplies that corner in a larger
graph. Here we test the original graph.

## Which cuts should we keep?

For an oriented edge $uv$ take its **semicube**

$$
S(u,v)=\{z:d(z,u)<d(z,v)\}.
$$

Keep the distinct sets missing $o$. The row at $x$ consists of those
sets containing $x$. In a square, two parallel edges oriented towards
the same side give the same set. Counting both would double one bit
of distance.

The proof in [Semicube](../GGT/Metric/Semicube.lean) works even for
infinite connected graphs that admit exact walls or are median. In
these graphs two facts hold. Every vertex is nearer
one endpoint of an edge than the other. Also, when $x$ belongs to
$S(u,v)$ and its neighbour $y$ does not, $S(x,y)=S(u,v)$.
Together these imply that exactly one retained side changes along
$xy$, and it separates $x$ from every vertex nearer $y$.
This is the [local wall criterion](Walls.md#a-test-on-edges).

Why do these two facts hold?

* **Given exact walls**, the single bit changed along $uv$ determines
  the nearer endpoint. If a vertex agrees with $u$ on that bit, the
  interval to $v$ contains $u$, and conversely. Thus any edge crossing
  this side changes the very same bit. The theorem
  `IsWallMap.isWallMap_edgeSides` lets us forget the original labels.
* **Given medians**, the median of $u,v,z$ must be $u$ or $v$.
  Hence the distances to adjacent endpoints differ by one.
  The crossing argument below gives
  `IsMedianGraph.isWallMap_edgeSides` directly from median uniqueness.

Suppose $x$ is nearer $u$ and $y$ nearer $v$ as above. The unit differences
force $d(x,u)=d(y,v)=k$ and $d(x,v)=d(y,u)=k+1$. If some $z$ were nearer
$u$ and nearer $y$, consider the medians of $(u,x,z)$ and $(v,y,z)$.
Both are medians of $(v,x,z)$. For the first, extend shortest routes
ending at $u$ from $x$ and $z$ by the edge to $v$. For the second,
extend routes ending at $y$ from $v$ and $z$ by the edge to $x$.
Uniqueness identifies the two medians as a single vertex $m$.
Since $m$ lies between $z$ and each of $x,y$, it is one step nearer
$y$ than $x$. But $m$ lies between $u$ and $x$, so the route from
$u$ through $m$ to $y$ has length $k-1$, contradicting $d(u,y)=k+1$.
Interchanging the two ends of both edges gives the other inclusion.

## What does the computation certify?

The functions in [MedianTest](../GGT/Metric/MedianTest.lean) require
a finite vertex type with decidable equality. Every correctness theorem
assumes the supplied list at each vertex enumerates exactly its neighbours.
The three decision theorems require neither a wall table nor a prior
connectivity proof.

1. With $n$ vertices, count the [breadth-first balls](../GGT/Graph/BreadthFirst.lean)
   of radii $0$ through $n-1$ around $u$ that miss $z$. For reachable
   vertices this is their distance, since a shortest path is simple.
   For an unreachable pair the count is $n$ (`steps_of_unreachable`).
   Form both sides of each edge and collect the rows described above.
2. For every ordered pair $x,y$, require $x$ to occur in the breadth-first
   layer about $y$ indexed by the size of the symmetric difference of
   their rows. Unreachable pairs fail at every layer. A pass certifies
   connectivity and the actual rows (`certified`). Conversely any exact
   wall map on a connected graph suffices (`exact_of_wallMap`).
   Thus `exactTest_iff` can use finite subsets of the vertex set as labels.
3. On success, `medianTest` checks whether the [majority](Medians.md)
   of every triple of rows occurs. For a Cayley graph, `cayleyTest`
   uses the [intersection test](RootedMedians.md) at the identity.
   Left translation brings any third vertex there, and the identity
   row is empty. The theorems `medianTest_iff` and `cayleyTest_iff`
   prove both directions, since a median graph always passes step 2.

The [executable tests](../GGTTest/Metric/MedianTest.lean) start with the
neighbours from the [dihedral examples](../GGT/Examples/DihedralCube.lean)
and the [six-cycle and punctured cube](../GGT/Examples/RootedLimits.lean).

| Graph | Distance check | Median check |
| --- | --- | --- |
| Order-eight dihedral group, three reflections | Passes, six oriented sides and three retained | Passes both tests |
| Same group, generator list giving an odd walk | Fails | Cayley test rejects |
| Six-cycle | Passes | Cayley test rejects |
| Cube missing its top corner, rooted at the bottom | Passes | Intersections pass, majority fails |

The tests also accept a single vertex and reject two isolated vertices.
The implementation recomputes balls and is intended for small examples.
For efficient partial cube recognition see [Eppstein, Theorem 1](https://arxiv.org/pdf/0705.1025#page=19).
We make no quadratic time claim for this implementation. Starting
with a group presentation still requires a separate way to obtain the
finite graph.
