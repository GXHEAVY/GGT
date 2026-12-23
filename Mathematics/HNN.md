# Why does an HNN extension act on a tree?

**Source.** [*Groups acting on trees*, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5)
gives the tree, its vertex degrees and the stabilisers. The notes rule out
loops by normal forms. Here the [cut argument for amalgams](BassSerre.md)
adapts to a single vertex orbit.

## One vertex orbit, one edge orbit

Take subgroups $A,B$ of $G$ and an isomorphism $\varphi:A\to B$.
[Mathlib's HNN extension](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/HNNExtension.lean)
adjoins a stable letter $t$ with $ta=\varphi(a)t$. Write $E$ for the
resulting group and identify $G$ with its image using `HNNExtension.of_injective`.

Draw a vertex $gG$ for each left coset in $E/G$. Draw the edge
$gG\to gtG$ for each $g\in E$. The arrow helps us keep track of the
endpoints in the underlying undirected graph. Appending a base element
does nothing to a vertex, while appending $t$ or $t^{-1}$ traverses an
edge. These moves reach every vertex.

Which elements give the same edge? Replacing $g$ by $gb$ for $b\in B$
leaves both endpoints fixed because $bt=t\varphi^{-1}(b)$. To show these
are all the repetitions, we construct a cut.

## A test for crossing one edge

Imagine one bit for each $z\in E$. The shift $S_g$ reads a labelling $f$
at $zg$ instead of $z$. Let $T$ flip exactly the bits indexed by $B$.
Let the base group act by shifts and let the stable letter act by $T S_t$.
These permutations respect the defining equation because $T$ commutes
with shifts by elements of $B$.

$$
(T S_t)S_a=T S_{\varphi(a)}S_t=S_{\varphi(a)}(T S_t).
$$

The universal property gives an action $\rho$ of $E$. Label $gG$ by
$\rho(g)0$, where $0$ denotes the all-zero labelling. The base group
fixes this labelling, so the definition is independent of the representative.

At coordinate $z$, the two labels for $gG$ and $gtG$ differ precisely when
$zg\in B$. Indeed, $\rho(t)0$ is the indicator of $B$. Applying $\rho(g)$
to both labellings shifts the comparison to $zg$, since a simultaneous flip
preserves agreement. This also works for inverses.

Read the bit at $x^{-1}$. It changes precisely on the edges with $g\in xB$.
All of these have the same ordered endpoints. This proves three facts at once.

- The endpoints differ, and even the unordered pair recovers the coset $xB$.
- No group element reverses an edge.
- Deleting the edge separates its endpoints, so every edge is a bridge.

The graph is therefore a tree.

## What can be read from the tree?

| At $gG$ | Representative | Stabiliser | Choices |
| --- | --- | --- | --- |
| Vertex | $gG$ | $gGg^{-1}$ | |
| Outgoing edge | $gG\to gtG$ | $gBg^{-1}$ | $G/B$ |
| Incoming edge | $gt^{-1}G\to gG$ | $gAg^{-1}$ | $G/A$ |

Left multiplication gives one vertex orbit and one edge orbit. The quotient
is a loop. Lean records these orbits and the absence of inversions separately,
since a simple graph on one vertex cannot encode a loop. The neighbours
are in bijection with the disjoint union of the two coset spaces, including
when an index is infinite.

The vertices $t^iG$ for $i\in\mathbb Z$ form a line. Two successive forward
steps cannot reverse an edge, so the [line criterion](TreeAutomorphisms.md)
applies. The stable letter translates this line by one. If $A=B=G$, both
indices are one and the line uses both neighbours at each vertex. Connectivity
then makes the line the entire tree. This includes the trivial base group.

Finally every finite subgroup of $E$ fixes a vertex by the bounded-orbit
argument. Hence a single conjugation takes the entire subgroup into $G$.

## Ends when the base is finite

By [invariance of ends](Ends.md), the orbit map identifies the ends of the
group for any finite generating family with those of the tree. Indeed the
action is transitive on vertices, and the stabiliser of the base vertex is
finite by hypothesis. When $A=B=G$, the stable letter's axis fills the tree,
giving two ends. Otherwise $[G:A]+[G:B]\ge 3$, so the tree and the group
both have uncountably many ends.

The [examples](../GGTTest/BassSerre/Ends.lean) keep the base $C_2$ fixed
and change the associated subgroups from the whole base to the trivial
group. An infinite base, as in the [Baumslag–Solitar groups](BaumslagSolitar.md),
prevents this use of the orbit map. If that infinite base is finitely
generated and both associated subgroups have finite index in it, the
[subgroup criterion](Commensurated.md) instead gives one end for the group.

## What if the associated subgroups have infinite index?

Peterson and Thom, [§5.1](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18),
call an infinite subgroup $H$ **q-normal** in $E$ if the elements $g$
with $H\cap gHg^{-1}$ infinite generate $E$. We use their definition
and the [almost invariant label criterion](Ends.md#testing-one-end-with-subsets)
to obtain the following implication. If $E$ is finitely generated and
$H$ is one-ended and q-normal, then $E$ is one-ended.

To see this, take an almost invariant label $f$ on $E$. In each coset
$xH$ it has a single value $c(x)$ outside a finite set since $H$ has one
end. For a generator $g$ as above, vary $k$ in $H\cap gHg^{-1}$. Then
$xk$ belongs to $xH$ and $xkg$ belongs to $xgH$. Both vary injectively,
so we can avoid the two finite exceptional sets. We can simultaneously
avoid the exceptions to $f(xk)=f(xkg)$. Thus $c(x)=c(xg)$ and, by
generation, all cosets have the same value. As in the
[amalgam argument](BassSerre.md#gluing-over-an-infinite-subgroup),
finite generation of $H$ leaves only finitely many exceptional points
in the whole group.

In an HNN extension the base subgroup $G$ and the stable letter generate.
Each base element preserves $G$ by conjugation, and $G\cap tGt^{-1}$
contains $B$. Thus **a one-ended base and infinite associated subgroups
give a one-ended extension**, regardless of their indices.

The [example](../GGTTest/BassSerre/Gluing.lean) uses the base $\mathbb Z^2$
and identifies its horizontal axis with its vertical axis. Both subgroups
have infinite index. The base being one-ended matters to this proof. For
a cyclic base, use the preceding finite-index argument instead.

## Reusing the proofs

All HNN declarations are in `BassSerre.HNN`.

- [Graph and cuts](../GGT/BassSerre/HNN.lean) gives `isTree` and `edge_eq`.
- [Incidence](../GGT/BassSerre/HNNIncidence.lean) gives `edgeEquiv`, `neighbors`,
  `stabilizer_vertex`, `fixes_edge_iff` and `fixes_incoming_iff`.
- [Action](../GGT/BassSerre/HNNAction.lean) gives `stable_translates`,
  `axis_bijective`, `valence` and `finite_subgroup`. The
  [general tree action lemma](../GGT/Tree/Action.lean) also applies to amalgams.
- [Ends](../GGT/BassSerre/HNNEnds.lean) gives `exists_ends_equiv`, `card_ends`
  and `uncountable_ends` for finite bases.
- [q-normality](../GGT/Ends/QNormal.lean) gives `Group.OneEnded.of_qNormal`.
  The [HNN application](../GGT/BassSerre/HNNOneEnd.lean) gives `generators`,
  `isQNormal_base` and `oneEnded_of_base`.
- The [checks](../GGTTest/BassSerre/HNN.lean) identify the trivial-base tree
  with the integer graph and test the edge stabiliser convention.
