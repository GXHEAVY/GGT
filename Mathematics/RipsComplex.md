# How much must a Rips complex grow to compare two maps?

**Sources.** [Druţu and Kapovich, §9.2.1](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=317)
and [Lemma 9.28](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
give the Rips construction and the scale change for a coarse Lipschitz map.
We prove the face estimate in their [Proposition 9.32](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=319).
[Chazal, de Silva and Oudot, proof of Proposition 3.3](https://arxiv.org/pdf/1207.3885#page=5)
use unions of image faces to test contiguity. See their
[§4.2.1](https://arxiv.org/pdf/1207.3885#page=7) for the Vietoris–Rips filtration.

At scale $r\ge 0$, a **face** is a finite nonempty set of points
whose pairwise distances are at most $r$. Increasing the scale
keeps every old face. At scale zero a metric gives only singletons.
We allow pseudometrics, so distinct points at distance zero can
also form an edge.

A map is simplicial at given source and target scales if it sends
every source face to a target face. Vertices may coincide after
mapping. A constant map sends even a large simplex to one point.
If $d(fx,fy)\le Ld(x,y)+A$ for nonnegative $L,A$, the image of
an $r$-face is an $(Lr+A)$-face by applying the inequality to
each pair of vertices.

## Two bounds and why they differ

Suppose $f$ and $g$ both take $r$-faces to $t$-faces and
$d(fx,gx)\le c$ for all $x$. **For every source face at scale
$r$, the union of its two images is a face at scale $t+c$.**
The maps are then called contiguous at that target scale.
Pairs in a single image already satisfy the bound. For a mixed
pair use

$$
d(fx,gy)\le d(fx,fy)+d(fy,gy)\le t+c.
$$

On the real line, compare the identity and translation by one
on $\{0,1\}$. Both image edges have length one. Their union
contains $0$ and $2$, so scale two is necessary.

Now suppose only that $u$ moves each point by at most $c$.
For an $r$-face $s$, each point of $s\cup u(s)$ lies within
$c$ of some point of $s$. This gives **$r+2c$**. The extra
allowance matters. Move zero to $-1$ and send every other real
number $x$ to $x+1$. The unit edge now has endpoints $-1$ and
$2$. Its image already needs scale three.

## Returning by a quasi-inverse

The two composites of a [quasi-isometry and its quasi-inverse](QuasiIsometry.md)
move points a uniformly bounded distance. One $c$ thus works for
both spaces and every scale. Each composite is contiguous to the
identity after increasing $r$ to $r+2c$. More generally, two maps
are at [finite distance](QuasiIsometry.md#when-do-maps-have-the-same-effect)
exactly when each pair of corresponding outputs spans a face at
one common scale. No metric is needed on their domain for this test.

These are statements about finite sets of vertices. A geometric
homotopy with controlled tracks, maps on homology and higher coarse
connectivity require further arguments.

## Lean declarations

In [Metric.RipsComplex](../GGT/Metric/RipsComplex.lean) open `Metric`
and `NNReal`. Scales have type `ℝ≥0`.

* `ripsComplex`, `mem_ripsComplex` and `monotone_ripsComplex` use
  Mathlib's `AbstractSimplicialComplex`.
* `ripsComplex_map_le` uses `PreAbstractSimplicialComplex.map`
  and face inclusion. The image operations and vertex pairs use
  decidable equality on the output type. Classical instances suffice.
* `finiteDistance_iff_ripsComplex`, `ripsComplex_union_image` and
  `ripsComplex_union_self` give the comparison tests.
  `QuasiInverse.ripsComplex` handles both composites.

The [Lean tests](../GGTTest/Metric/RipsComplex.lean) check the unit
edge, the constant map, both sharp lower bounds and the existence
of a suitable inverse for every quasi-isometry.
