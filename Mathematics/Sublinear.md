# Can a median graph have a ball direction but no quasi-isometric ray?

**Sources.** Krön and Möller,
[Example 3.12, pp. 1005–1006](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=12),
give a graph with a metric end and no quasi-geodesic. Their example
with heights $\lfloor\sqrt{x}\rfloor$ has a strip and a vertex
adjacent to every point of its bottom row. This creates triangles.
For a median example we use the [simplex graph](Simplex.md) of
Bandelt and van de Vel, [§2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6).
We select nested components as in [Krön, proof of Theorem 5, case 1](https://arxiv.org/pdf/math/0010033#page=11).

**Yes.** In the example below every bounded-step sequence escaping
all balls has sublinear distance from the basepoint. This rules out
every [quasi-isometric embedding](QuasiIsometry.md) of the natural
numbers, including the simple rays of Krön and Möller's
[Definition 3.8](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9).

## Large overlaps without short jumps

Use labels $(i,j)$ with $i,j$ natural numbers. The layer $L_i$
consists of the $i+1$ labels with $j\le i$. Join every pair of
distinct labels within each layer and between successive layers.
The remaining labels are isolated. Take the simplex graph of this
base graph, with root the empty clique. A vertex is a finite clique
and its distance to the root is its size.

The cliques $A_n=L_n\cup L_{n+1}$ have size $2n+3$ and consecutive
ones share $n+2$ labels. A shortest path retains all shared labels.
Thus it stays outside the closed ball of radius $n$. The components
of $A_n$ outside these balls form a [ball direction](BallEnd.md).
For example, $A_2$ has size seven and shares four labels with $A_3$.
Their distance is eight. In general the jump costs $2n+4$, unlike
the [interval chain](CliqueSpeed.md). Large jumps for this particular
sequence alone would leave open the possibility of a better route.

## Every route slows down

Write $h(X)$ for the maximum first coordinate in a clique $X$,
with $h(\varnothing)=0$. Two facts control progress.

* If $d(X,Y)<|X|$, the cliques share a label. Otherwise their
  symmetric difference would contain $X$. Every label of $Y$ is
  at most one layer above the shared label, so $h(Y)\le h(X)+1$.
* We have $|X|\le 3(h(X)+2)+1$. Fix one label at level $i$ if
  possible. All other labels are in three possible layers, each
  containing at most $i+2$ valid labels. The extra one also covers
  the case of an isolated label.

Let $X_n$ have steps of length at most $B$. Assume that for each
$M$, eventually every $|X_n|$ exceeds $M$. Fix a positive block
length $R$. Eventually $|X_n|>BR$, whereas
$d(X_n,X_{n+R})\le BR$. Thus height increases by at most one per
block. Induction, absorbing finitely many initial values into $A$,
gives $R h(X_n)\le n+A$. Choosing $R=3K+1$ yields

$$
\forall K\in\mathbb N\quad\exists A_K\quad\forall n\quad
K |X_n|\le n+A_K.
$$

A quasi-isometric embedding would have bounded steps and would
satisfy $n\le C|X_n|+D$ for fixed natural numbers $C,D$, by
comparison with its initial point. This forces escape. Using
$K=2C$ then gives $n\le A_{2C}+2D$ for all $n$, a contradiction.
Mere unboundedness of the sequence would not justify the block argument.

## Lean results

* [Overlap](../GGT/Ends/Overlap.lean) proves
  `SimpleGraph.Simplex.inter_subset_of_interval` and constructs
  `ofOverlap` for any sequence sharing more than $n$ labels at step $n$.
* [SlowChain](../GGT/Examples/SlowChain.lean) defines `base`, `layer`,
  `level`, `height` and `direction` and proves `height_step` and `size_bound`.
* [Sublinear](../GGT/Examples/Sublinear.lean) proves `block_bound`,
  `sublinear` and `no_embedding` in `SlowChain`.
  The [tests](../GGTTest/Ends/SpeedTest.lean) check the three numbers
  for $n=2$, apply sublinearity assuming an adjacent sequence reaches
  this direction and combine the median, existence and nonembedding results.
