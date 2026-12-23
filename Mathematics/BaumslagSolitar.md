# How short can a large power be?

**Sources.** Forester, [presentation (3.4) and §4](https://math.ou.edu/~forester/papers/lattices10.pdf),
describes the group and its tree. Cyr, Franks, Kra and Petite,
[Examples 3.7](https://sites.math.northwestern.edu/~kra/papers/distortion.pdf#page=6),
use a base expansion to write very large powers with few letters.

## A tree with two different indices

For nonzero integers $m,n$, the Baumslag–Solitar group has presentation

$$
BS(m,n)=\langle a,t\mid t a^m t^{-1}=a^n\rangle.
$$

Use the [HNN construction](HNN.md) with infinite cyclic base and identify
the subgroups of multiples of $m$ and $n$ by $mk\mapsto nk$. The Lean
construction checks the relation and proves its universal property. Any
pair satisfying the relation in another group is the image of $a,t$ under
a unique homomorphism. The base embeds, so $a$ has infinite order.
Every torsion element in an HNN extension generates a finite subgroup
conjugate into its base. Thus $BS(m,n)$ is torsion-free.

The indices give $|m|$ incoming and $|n|$ outgoing edges per vertex.
Forester describes the positive case. Using absolute values also covers
negative exponents. In $BS(2,3)$ the tree has degree five. At the base
vertex, $a^2$ fixes the incoming edge from $t^{-1}G$ and moves the
outgoing edge to $tG$ because three does not divide two.

When $|m|+|n|\ge 3$ the **tree** has uncountably many ends. Every vertex
stabiliser is infinite, so our [orbit comparison](PeriodicGraphs.md)
cannot transfer this count to the group. In fact the **group has one
end** for every nonzero pair of exponents. The cyclic base is infinite,
finitely generated and commensurated, and the stable letter gives infinitely
many base cosets. This is the [subgroup criterion](Commensurated.md).

## Compressing the cyclic subgroup

Suppose $tat^{-1}=a^q$ for an integer $q\ge 2$. In any word metric, put
$D=(q-1)|a|+2|t|$. Divide $k$ by $q$, writing $k=qu+v$ with $0\le v<q$.
Then

$$
a^k=t a^u t^{-1}a^v.
$$

Each division costs at most $D$ letters. Induction gives $|a^k|\le Dr$
for every $0\le k<q^r$. For example, in $BS(1,2)$ the word
$t^{10}a t^{-10}$ represents $a^{1024}$ using only 21 letters.

Two consequences follow.

- If $a$ has infinite order, the $q^r$ powers are distinct. The ball of
  radius $Dr$ therefore has at least $q^r$ elements. With the standard
  generators of $BS(1,2)$ this gives at least $2^r$ elements at radius $3r$.
  The growth is exponential for every finite generating family.
- Intrinsically $q^r$ has length $q^r$ in the unit-step integer metric.
  Its image has length at most $D(r+1)$. This rules out every affine
  reverse bound. The inclusion of the base in $BS(1,q)$ is injective
  and fails to be a quasi-isometric embedding for any finite generators.

The compression argument uses the single relation. The growth lower bound
also uses infinite order. We have only applied this estimate to $BS(1,q)$
with positive $q\ge 2$.

## Reusing the proofs

- [Construction](../GGT/Examples/BaumslagSolitar.lean) gives `BaumslagSolitar.BS`,
  `relation`, `lift`, `hom_ext`, `valence`, `torsionFree`, `tree_ends` and `one_end`.
- [Power conjugation](../GGT/Growth/PowerConjugation.lean) gives
  `Group.Generators.wordLength_pow_lt_base` and `exists_short_power`.
- [Growth](../GGT/Examples/BaumslagSolitarGrowth.lean) gives `pow_le_wordGrowth`,
  `not_subexponential` and `distorted`.
- The [checks](../GGTTest/Examples/BaumslagSolitar.lean) include $BS(-2,3)$,
  $BS(2,3)$ and $BS(1,2)$.
