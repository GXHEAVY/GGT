# When is an amalgamated product amenable?

**Sources.** The [proof of Lemma 4.2](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2011/2010_093.pdf#page=13)
recalls the free subgroup obstruction for a nondegenerate amalgam. Löh,
[Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151),
gives the inheritance properties for amenability. We prove the obstruction
using the two sides of a [tree edge](BassSerre.md).

Let $C$ embed into $A$ and $B$. Then $A *_C B$ is amenable exactly when
**both factors are amenable** and at least one of the following holds.

- One of the embeddings is onto.
- The image has index two in each factor.

The first case reduces to the other factor. For the rest of the argument,
identify the three groups with their images and assume both embeddings are
proper. No finiteness assumption is needed.

## Counting disjoint branches

Consider the base edge with endpoints $x=A$ and $y=B$. Let $S$ be the
side closer to $y$. Its complement is the side closer to $x$.
If the group is amenable it induces an invariant probability on vertices
by pushing forward along an orbit map. Write $p$ for the mass of $S$
and $q$ for the mass of its complement.

The subgroup $A$ fixes $x$ and moves $y$ through neighbours of $x$.
Different neighbours give disjoint branches. If $[A:C]\ge 3$, we can
choose three disjoint translates of $S$. Similarly $[B:C]\ge 2$ gives
two disjoint translates of its complement. Hence

$$
3p\le 1,\qquad 2q\le 1,\qquad p+q=1.
$$

These inequalities are incompatible. Interchanging the endpoints leaves
only the two-by-two case. This argument uses just the orbit of one edge.
It applies to any action on a tree with an invariant probability on vertices
when neither endpoint stabiliser contains the other.

In Lean the relative index of an infinite-index subgroup is recorded as
zero. The proof chooses distinct cosets directly and concludes that each
index equals two. This also excludes infinite indices.

## Why the line case works

Choose $a\in A\setminus C$ and $b\in B\setminus C$. The tree has degree
two everywhere, and $ab$ translates it by two. The subgroup $C$ is amenable
as a subgroup of $A$. It is normal in both factors by the index-two
assumption, and $a^2,b^2$ lie in $C$.

First adjoin $ab$ to $C$. The [averaging argument](HNNAmenability.md)
applies because $ab$ normalises $C$. The resulting subgroup $D$ is amenable.
Next adjoin $a$. It sends $C$ to itself by conjugation, and

$$
a(ab)a^{-1}=a^2 b^2(ab)^{-1}\in D.
$$

The averaging argument applies again. The resulting group contains $a$
and $b$, and these together with $C$ generate both factors. This proves
amenability. The positive argument works even if the factors satisfy
additional relations.

## Examples and Lean statements

| Factors | Edge subgroup maps | Amenable |
| --- | --- | --- |
| $C_2,C_2$ | Trivial subgroup | Yes |
| $C_2,C_3$ | Trivial subgroup | No |
| $\mathbb Z,\mathbb Z$ | Multiply by two on both sides | Yes |
| $\mathbb Z,\mathbb Z$ | Multiply by two and three | No |

- [Index two](../GGT/Amenability/IndexTwo.lean) gives
  `MulAction.HasInvariantProbability.of_two_index_two`.
- [Endpoint stabilisers](../GGT/BassSerre/Amenable.lean) gives
  `SimpleGraph.IsTree.stabilizer_relIndex_of_probability` and `BassSerre.amenable_iff`.
- [Product criteria](../GGT/BassSerre/ProductAmenability.lean) gives
  `BassSerre.Amalgam.amenable_iff` for injective maps and
  `BassSerre.FreeProduct.amenable_iff` for two nontrivial factors.
- [Checks](../GGTTest/BassSerre/Products.lean) covers all four rows.
