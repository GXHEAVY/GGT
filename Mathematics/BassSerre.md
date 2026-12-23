# How does a free product act on a tree?

**Source.** [*Groups acting on trees*, Theorems 4.3 and 4.7, Corollary 4.15](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
describe free products, amalgamated products and finite subgroups. The notes
prove acyclicity by normal forms. Our proof constructs a cut for each edge
using the universal property of the product.

## One edge and all its translates

Start with two subgroups $A,B$ of a group $G$. Draw a vertex for every
left coset $gA$ and a second kind of vertex for every left coset $gB$.
Keep the kinds distinct, even if the subgroups coincide. For each $g$ join
$gA$ to $gB$. Write $C=A\cap B$.

Two elements $g,h$ draw the same edge precisely when $g^{-1}h$ belongs
to both subgroups. Thus the edges are indexed by $G/C$. At $gA$ the
neighbours are $gaB$ for $a\in A$. Two choices give the same neighbour
when they differ by an element of $C$. This gives the following description,
including infinite indices.

| Object | Stabiliser under left multiplication | Number of neighbours |
| --- | --- | --- |
| $gA$ | $gAg^{-1}$ | $[A:C]$ |
| $gB$ | $gBg^{-1}$ | $[B:C]$ |
| Edge $gC$ | $gCg^{-1}$ | |

There are two vertex orbits and one edge orbit. The action preserves the
vertex kinds, so it cannot invert an edge. If $A$ and $B$ generate $G$, the
graph is connected. Appending an element of one factor to an edge label
keeps the corresponding endpoint fixed.

For the ordinary free product the two factor images intersect trivially.
For a product amalgamating a common subgroup via injections, Mathlib's
[pushout theorem](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/PushoutI.lean)
identifies their intersection with the image of the common subgroup.
In both cases the graph is a tree.

## Why every edge separates its endpoints

The remaining question is whether a detour can connect the endpoints of
an edge after we remove it. Here is the labelling argument in the proof.

Think of a labelling as one bit at each element of $G$. Let $S_g$ shift
the arguments of a labelling, so $(S_g f)(z)=f(zg)$. Let $T$ flip all
bits on $C$ and leave every other bit alone.

1. Let $A$ act by the shifts $S_a$. This action fixes the all-zero labelling.
2. Let $B$ act by $T S_b T$. This action fixes the indicator of $C$.
3. For $c\in C$, shifting by $c$ preserves $C$, so the two actions agree.
   The universal property gives one action $\rho$ of $G$ on labellings.

Label the vertex $gA$ by $\rho(g)0$ and $gB$ by $\rho(g)1_C$. The fixed
labellings make both choices independent of the coset representative.
At any coordinate $z$, the labels of the endpoints differ exactly when
$zg\in C$. Indeed, shifting reads the original labellings at $zg$, and
flipping the same bit in both preserves whether they agree.

Now focus on a single edge $eC$ and read just the coordinate $e^{-1}$.
A step changes this bit exactly when it crosses the edge $eC$. The endpoints
have different bits, so there is no detour. Every edge is a bridge, which
rules out cycles.

In Lean this proof uses propositions as bits. For a pushout of arbitrary
homomorphisms the graph construction still works on the **images**. Identifying
the stabilisers with the original embedded groups requires injectivity.

## What the tree gives back

**Elements.** An element fixes a vertex precisely when some conjugate belongs
to a factor. All other elements translate a line by the
[tree automorphism theorem](TreeAutomorphisms.md). For $a\in A\setminus C$
and $b\in B\setminus C$, the segment $A,\ aB,\ abA$ repeats without
backtracking. The translation length of $ab$ is two.

**Finite subgroups.** A finite subgroup has a finite orbit, so it fixes a
vertex because the action has no edge inversions. A single conjugation takes
the whole subgroup into one factor.

**Ends.** For $C_2 * C_3$ the two vertex degrees are two and three. A ray can
be forced to continue at a vertex of degree two, but at the next vertex it
has at least two forward choices. Repeating each bit of a binary sequence for
two steps makes the [branching argument](Ends.md) work here too. The graph
action has finite stabilisers and two vertex orbits. Graph Švarc–Milnor and
invariance of ends now give uncountably many ends for any finite generating
family.

For an amalgam $A *_C B$ of **finite** groups along embeddings, put
$p=[A:C]$ and $q=[B:C]$. These are the two vertex degrees, so the same
argument and the [line calculation](Ends.md) give the following cases.

| Indices | Ends of the group | Reason |
| --- | --- | --- |
| Either index is one | None | One factor contains the other, so the group is finite. |
| Both are two | Two | The translation axis above exhausts the tree since every vertex has degree two. |
| Both are at least two and one is at least three | Uncountably many | Every edge has a branching endpoint. |

For example, the infinite dihedral group $C_2 * C_2$ and the amalgam
of two copies of $C_2\times C_2$ along the first coordinate both have
two ends. The [checks](../GGTTest/BassSerre/Ends.lean) use arbitrary finite
generating families. The [coset tree calculation](../GGT/BassSerre/CosetEnds.lean)
itself only uses the indices in the line and branching cases. Transferring
that conclusion to the group uses finite vertex stabilisers.

## When the factors are infinite

Suppose $A$ is infinite and finitely generated and both indices $p,q$
are finite and at least two. The amalgam has **one end**. Indeed the
tree is locally finite. Successive powers of $ab$ move the vertex $A$
two steps at a time along the axis above. Its orbit is therefore infinite,
and its stabiliser is $A$. Apply the [one-orbit criterion](Commensurated.md).

For example, glue two copies of $\mathbb Z$ by multiplication by two and
three. The tree has degrees two and three just as for $C_2*C_3$, but the
[tests](../GGTTest/BassSerre/Products.lean) show that the group has one end.
The same proof works with multiplication by two on both sides, where the
tree is a line. In Lean, requiring `2 ≤ (φ i).range.index` excludes infinite
index because Mathlib records that case as zero.

## Gluing over an infinite subgroup

Koberda, [sketch of Theorem 15.3.2, pp. 488–489](https://par.nsf.gov/servlets/purl/10421578#page=15),
uses gluing in the setting of right-angled Artin groups. We prove the
case of **two one-ended factors**. If $G$ is generated by one-ended
subgroups $A$ and $B$ with infinite intersection, then $G$ has one end.
This applies in particular to $A *_C B$ with $C$ infinite. Both indices
may be infinite, and we need no finite generating set for $C$.

Take an [almost invariant label](Ends.md#testing-one-end-with-subsets)
on $G$. Restricted to any left coset $xA$ it is almost invariant under
the right action of $A$. Thus it has a single value off a finite subset
of that coset. The same holds for $xB$. The two values agree because
$x(A\cap B)$ is infinite. Write $c(x)$ for their common value.

Changing $x$ to $xa$ for $a\in A$ leaves $xA$ unchanged, so $c(xa)=c(x)$.
The same reasoning works for $B$. Since $A$ and $B$ generate $G$, the
value is independent of $x$. Only finitely many cosets of $A$ can have
any exceptions at all, by the [finite generating set argument](Commensurated.md).
Each contributes finitely many exceptions. Thus the original label is
constant outside a finite set and $G$ has one end.

The [Lean theorem for generating subgroups](../GGT/Ends/Gluing.lean)
is `Group.OneEnded.of_sup`. Its [amalgam corollary](../GGT/BassSerre/AmalgamOneEnd.lean)
uses Mathlib's intersection theorem for the two embedded factors.
The [test](../GGTTest/BassSerre/Gluing.lean) glues two copies of
$\mathbb Z^2$ along the first coordinate axis and checks both infinite
indices. This lies outside the finite-index argument above.

## Reusing the proofs

- [Coset graph](../GGT/BassSerre/CosetGraph.lean) and [incidence](../GGT/BassSerre/Incidence.lean)
  work for arbitrary subgroups. `edgeEquiv`, `leftNeighbors` and `rightNeighbors`
  give bijections before any counting.
- [Cuts](../GGT/BassSerre/Cut.lean) gives `BassSerre.isTree_of_shift`.
  [Free products](../GGT/BassSerre/FreeProduct.lean) use `Monoid.Coprod`.
  [Amalgams](../GGT/BassSerre/Amalgam.lean) use `Monoid.PushoutI` indexed by `Bool`.
- [Actions](../GGT/BassSerre/Action.lean) gives `translates_iff`, `product_translates`
  and `finite_subgroup` for any pair of subgroups whose coset graph is a tree.
- [Ends of free products and amalgams](../GGT/BassSerre/Ends.lean) uses the
  [orbit map](../GGT/Ends/Orbit.lean). The [checks](../GGTTest/BassSerre/Products.lean)
  also test the amalgam of two copies of ℤ along multiplication by two and three.
  A nonidentity element of the common subgroup fixes the base edge.
