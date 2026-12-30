# When can adding edges make a direction geodesically visible?

**Sources.** [Seward, proof of Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
uses bounded additions of edges to obtain a Hamiltonian path.
[Krön and Möller, Definition 3.8](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9),
test ambient distances along a simple ray.
[Krön, Theorem 6](https://arxiv.org/pdf/math/0010033#page=13),
gives a homeomorphism of proper metric ends under quasi-isometry.
We use the set-level correspondence and test individual
[ball directions](BallEnd.md) using quasi-isometric embeddings, and
ask for a geodesic after adding selected edges.

## A criterion on a fixed vertex set

Let $D$ be a connected graph with basepoint $o$. Say a direction
$a$ **admits a quasi-isometric ray** if some
[quasi-isometric embedding](QuasiIsometry.md) of the natural numbers
eventually lies in each selected component. The sequence can start
anywhere and can have jumps and repetitions.

This holds exactly when there are a positive integer $R$ and a
graph $E$ on the same vertices satisfying both conditions below.

* Retain all edges of $D$. Every new edge joins vertices whose
  original distance is at most $R$.
* The direction corresponding to $a$ under the identity contains a
  [geodesic ray starting at $o$](Visible.md) in $E$.

The new graph may depend on the direction. It need not be median.
Adding [all eligible edges](GraphPower.md) has a different effect.

The distances satisfy $d_E\le d_D\le R d_E$. Thus the identity
carries ball directions bijectively between the graphs. A
quasi-isometric embedding sending a direction to another one
carries any witnessing sequence to a witness by composition.
For a quasi-isometry a quasi-inverse gives the reverse implication,
since the composites move vertices a bounded distance. In particular
a geodesic in $E$ supplies a quasi-isometric ray in $D$.

## Selecting the edges

For the other implication let $r$ witness the original property.
Use an integer $C\ge 1$ for both multiplicative and additive bounds.
Put $L=d_D(o,r(0))$ and $T=C+CL+C$. Set $s(0)=o$, and for $i>0$
take $s(i)=r(Ti)$. Consecutive samples have distance at most
$L+CT+C$, so we can add edges between them. The tail still reaches
each chosen component in the enlarged graph.

For $i<j$ the lower distance estimate gives

$$
T(j-i)\le C d_D(s(i),s(j))+CL+C.
$$

As $j-i\ge 1$, the choice of $T$ gives $j-i\le d_D(s(i),s(j))$.
In particular consecutive samples are distinct. This inequality
keeps the added edges from creating a shortcut along the sequence.

Indeed, if $x$ is reachable from $o$ in at most $k$ new-graph steps,
then $j\le k+d_D(x,s(j))$ for every $j$. It holds at $o$.
Taking an old edge preserves it by the triangle inequality. If the
next edge goes from $s(i)$ to $s(i+1)$ or $s(i-1)$, the bound at
$s(i)$ gives $i\le k$. The new index is at most $k+1$, so the
sample inequality re-establishes the bound for every $j$.
Taking $x=s(j)$ now shows that the $j$ steps along the samples are
shortest.

The [interval chain](CliqueSpeed.md) therefore becomes visible after
suitable additions. In the [layer graph](Sublinear.md) no such
choice of edges works.

## Lean results

* [QuasiVisible](../GGT/Ends/QuasiVisible.lean) defines
  `SimpleGraph.BallEnd.QuasiVisible` with integer bounds and proves
  `BallEnd.quasiVisible_iff` and `MapsBallEnd.quasiVisible_iff`.
* [Shortcuts](../GGT/Ends/Shortcuts.lean) proves
  `BallEnd.QuasiVisible.sample`, `Connected.withSteps_dist` and
  `BallEnd.quasiVisible_iff_shortcuts`. The [tests](../GGTTest/Ends/RayTests.lean)
  apply the criterion in both directions and test transport
  along the [star projection](StarBall.md).
