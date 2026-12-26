# When is an HNN extension amenable?

**Sources.** Löh, [Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151),
gives the inheritance properties for amenability. The
[proof of Lemma 4.2](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2011/2010_093.pdf#page=13)
recalls the free subgroup obstruction for non-ascending extensions.
[*On the space of subgroups of Baumslag–Solitar groups I*, p. 3](https://arxiv.org/pdf/2210.14990#page=3)
states the numerical criterion below. Our proof works directly with
[probabilities on all subsets](Amenability.md).

Let $E$ be the [HNN extension](HNN.md) of $G$ identifying $A$ with $B$
by $tat^{-1}=\varphi(a)$. Then

$$
E\text{ is amenable}\quad\Longleftrightarrow\quad
G\text{ is amenable and }(A=G\text{ or }B=G).
$$

There are no finite generation or index assumptions. The condition on $G$
is necessary because it embeds in $E$ and amenability passes to subgroups.

## Why one full subgroup suffices

Suppose $G$ is amenable and $A=G$, so $tGt^{-1}\subseteq G$.
Start with a left-invariant finitely additive probability on $G$. Regard
it as a probability $p$ on $E$ concentrated on $G$ by intersecting each
set with $G$.

For $S\subseteq E$ form the averages

$$
M_N(S)=\frac1N\sum_{i=0}^{N-1}p(t^iS),\qquad N\ge 1.
$$

Each summand is invariant under left translation of $S$ by $g\in G$.
Indeed $t^ig=g_i t^i$ for some $g_i\in G$. This is why we use forward
powers. Translating $S$ by $t$ shifts the sequence one place. Only the
first and last terms change, so the difference of averages is at most $1/N$.

Use one ultrafilter refining the tails of the natural numbers to take
a limit for every $S$. Boundedness gives existence, and using the same
ultrafilter preserves finite sums. The resulting probability is invariant
under the base and $t$, hence under all of $E$. For $B=G$, use $t^{-1}$.
The [averaging theorem](../GGT/Amenability/Ascending.lean) works even if
the homomorphism from the amenable group into the target has a kernel.

## Why two proper subgroups obstruct amenability

Suppose both subgroups are proper. At the base vertex $x=G$, choose two
different outgoing neighbours and two different incoming neighbours.
Pair each outgoing neighbour $y$ with one incoming neighbour $z$.
For each pair some group element $r$ sends $z$ to $x$ and $x$ to $y$.
For $y=btG$ and $z=at^{-1}G$, with $a,b\in G$, take $r=bta^{-1}$.

Let $S_y$ be the set of vertices closer to $y$ than to $x$. The sets
$S_y$ for distinct neighbours are disjoint because a vertex can have
only one first step towards it from $x$. Moreover $rS_z$ is exactly the
complement of $S_y$. There are no distance ties across a tree edge.

An invariant probability on vertices would give $S_y\cup S_z$ mass one
for each pair. The two unions are disjoint, a contradiction. An invariant
probability on the group would push forward to one on the vertices via
the orbit map. This proves the obstruction directly on the tree.

## Testing growth against amenability

For **nonzero integers** $m$ and $n$, the [Baumslag–Solitar group](BaumslagSolitar.md)
$BS(m,n)$ has infinite cyclic base. Multiplication by $m$ and by $n$ gives
the two injective edge maps, with image indices $|m|$ and $|n|$. A zero
multiplier would collapse the entire edge group. Thus
[`BaumslagSolitar.amenable_iff`](../GGT/Examples/BaumslagSolitarAmenability.lean)
gives amenability exactly when $|m|=1$ or $|n|=1$.

| Group | Tree degree | Amenable | Reason |
| --- | --- | --- | --- |
| $BS(1,2)$ | 3 | Yes | Average forward translates. |
| $BS(-2,1)$ | 3 | Yes | Average inverse translates. |
| $BS(2,3)$ | 5 | No | Two disjoint pairs of branches. |

In particular $BS(1,2)$ has exponential growth, is amenable and contains
no rank-two free subgroup. Exponential growth alone cannot decide amenability.

## Reusing the proofs

- [Shift averages](../GGT/Amenability/ShiftMean.lean) gives `ENNReal.shiftMean_succ`.
- [Ascending extensions](../GGT/Amenability/HNN.lean) gives
  `HNNExtension.amenable_iff_of_ascending`.
- [Tree obstruction](../GGT/Amenability/Tree.lean) gives
  `SimpleGraph.IsTree.no_probability_of_four_branches`.
- [HNN criterion](../GGT/BassSerre/HNNAmenable.lean) gives `BassSerre.HNN.amenable_iff`.
- [Numerical criterion](../GGT/Examples/BaumslagSolitarAmenability.lean) gives
  `BaumslagSolitar.amenable_iff`. The [checks](../GGTTest/Examples/BaumslagSolitar.lean)
  cover all three rows.
