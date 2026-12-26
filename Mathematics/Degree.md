# Why degree bounds growth

[Löh, Corollary 5.2.15, pp. 136–137](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
compares two oriented closed connected manifolds of dimension $n$. If a
continuous map $f:M→N$ has nonzero degree, the word growth of $π_1(N)$ is
[quasi-dominated](GrowthTypes.md) by that of $π_1(M)$. This works for every
choice of finite generating families and basepoints. With Riemannian universal
covers the same comparison holds for volume growth upstairs at any two centres.

## What an orientation supplies

Löh takes the multiplier on fundamental classes in integral homology. We
take the dual multiplier $f^*u_N=d u_M$ on top integral cohomology. The
classical explanation for the same sign and integer is the evaluation formula
$⟨f^*u_N,[M]⟩=⟨u_N,f_*[M]⟩$, with each orientation class evaluating to one.
Lean defines the integer by the unique multiplier on cohomology, as
specified by [`degree_spec`](../GGT/Degree/Orientation.lean).

[Orientation](../GGT/Degree/Orientation.lean) packages a generator of top
cohomology and its local representatives. On each member of a simply connected
open basis, such as coordinate balls, take a compactly supported representative
of the generator. Extension by zero to the whole space gives the global class.
For nested balls the representatives differ by a coboundary with primitive
compactly supported in the larger ball. This is the local compatibility we use.
Compare [Hatcher, §3.3, p. 244](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=60)
for compact supports in the singular model.

Our [cochains](../GGT/Degree/Cochain.lean) are integer functions on tuples of
$n+1$ points, considered up to agreement near the diagonal, with the alternating
deletion differential. See [Connes and Moscovici, §1](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1985-1993/M_88_51/M_88_51_web.pdf#page=5)
for the Alexander–Spanier construction. The Lean theorem starts with
cohomological orientations. Constructing them from oriented atlases and
comparing with singular homology are outside this development.

For [`finiteIndex`](../GGT/Degree/FiniteIndex.lean), the source must be
compact, path connected and locally path connected, and the target Hausdorff.
[`wordGrowthLE`](../GGT/Degree/Growth.lean) also assumes the target is path
connected so that we can change its basepoint from $f(b)$ to any other point.
[`ballVolumesLE`](../GGT/Degree/Growth.lean) takes compact metric bases and
two supplied [locally isometric universal covers](UniversalCovers.md) with
Riemannian metrics upstairs. It compares the groups at $b$ and $f(b)$ directly.

## Why the induced image has finite index

Fix $b$ in $M$ and a basis neighbourhood of $f(b)$. For a point over this
neighbourhood, go there along a path from $b$, apply $f$ and close up inside
the neighbourhood. The [label](../GGT/Degree/Cosets.lean) of the resulting
loop is its coset modulo the image of $π_1(f)$. Changing the initial path
does not change the label. Local path connectedness makes the label locally
constant.

Only finitely many labels meet the pullback of a compact support. Split the
pulled-back local representative by those labels, testing the first vertex
of a tuple. At least one piece is nonzero modulo coboundaries, since their
sum represents the pullback of the orientation class. On a smaller chart,
[local constancy](../GGT/Degree/Localisation.lean) ensures that cutting a
supported coboundary still gives a coboundary near the diagonal. We can
therefore [transport](../GGT/Degree/Transport.lean) a nonzero piece along
paths by subdivision. Loops act transitively on the labels. Every label
must occur, proving [finite index](../GGT/Degree/FiniteIndex.lean).

## Growth and an example

[Lifting generator words](../GGT/Degree/Growth.lean) bounds the growth of
the image by that of the source. Passing to a finite-index overgroup preserves
the growth type. The [volume comparison](VolumeGrowth.md) now gives the
second assertion. For example, applying the word comparison to the identity of degree one
compares two arbitrary systems of generators on the same manifold. See the
[application checks](../GGTTest/Degree/Growth.lean). For a case where the
inequality forces the degree to vanish, see [hyperbolic targets](HyperbolicDegree.md).
