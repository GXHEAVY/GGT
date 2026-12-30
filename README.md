# GGT · Geometric group theory in Lean

**This is an early work in progress by GXHI LABS.**

GGT is a Lean 4 library of established results in geometric group theory and neighbouring
fields. The mathematical expositions explain the arguments and link to the formal proofs.
You can read them without installing Lean. To check the proofs or use them in your own
work, see [Build and test](#build-and-test).

## Where to start

- **Which steps count?** Compare [two reduced Coxeter words](Mathematics/CoxeterLength.md)
  for one element with [root translations](Mathematics/RootGraphs.md) and
  [neighbours in a honeycomb](Mathematics/PeriodicNets.md).
- **What survives repetition?** Start with [stable length](Mathematics/StableLength.md),
  compare the extension tests for [Coxeter words](Mathematics/CoxeterWindows.md)
  and [integer lamps](Mathematics/LampWindows.md), then see
  [where finite tests fail](Mathematics/NoWindowBound.md).
- **How does branching affect distance?** Follow the [tree boundary estimate](Mathematics/Trees.md)
  to [matching two copies of a graph](Mathematics/Doubling.md).

The articles explain the hypotheses and point to Lean declarations.
The declaration gives the precise statement checked by Lean. An example
computed at finitely many radii supports only those radii. When an application
uses an existence theorem from the literature, check which implication is
formalised and which input comes from the cited source.

## What is formalised

### Group actions and Schreier balls

[Vorobets, §4](https://arxiv.org/pdf/1112.4574#page=10) gives the definition of the
Schreier graph of an action and explains how words encode paths.
[How much of a group can we see from one point?](Mathematics/SchreierBalls.md)
explains when counting the points reached by generator steps gives the same answer
as counting group elements.

[SchreierBall.lean](GGT/GroupAction/SchreierBall.lean) proves that the radius-`r` ball
about a point is the image of the word ball under the orbit map. For a finite generating
family the counts agree exactly when the stabiliser contains no nonidentity element of
word length at most `2r`. The module also gives a verified algorithm for computing the
ball. Use `import GGT.GroupAction.SchreierBall` independently of the tree examples.

### Changing generators

[Löh, Proposition 4.2.5(1)](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=101)
compares word metrics. [Does growth depend on the generators?](Mathematics/ChangeGenerators.md)
explains why the size of a ball can change while subexponential growth at a point
is independent of the finite generating family. On the integers, adding a double
step changes the count from `2r + 1` to `4r + 1`.

Use [`GGT.Growth.WordLength`](GGT/Growth/WordLength.lean) for length bounds under
homomorphisms and [`GGT.Growth.ChangeGenerators`](GGT/Growth/ChangeGenerators.lean)
for the comparison of balls and the growth results.

[Löh, Definition 4.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=102)
gives comparisons [independent of generators](Mathematics/ChangeGenerators.md#comparing-spaces).
Use [Group.QuasiIsometric](GGT/Metric/WordComparison.lean) for groups and
[Group.GeometricProperty](GGT/Metric/GroupInvariant.lean) for properties preserved
under quasi-isometry, as in [§4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=128).

### Stable translation length and periodic words

[Michigan Math 636, §22, Exercise 36](https://public.websites.umich.edu/~alexmw/Math636Notes.pdf#page=71)
asks about escape rates. [Stable translation length](Mathematics/StableLength.md)
covers isometric actions on symmetric pseudometric spaces, changes of
generators, tree automorphisms and a zero-speed infinite-order element.
Positive speed is equivalent to a quasi-isometrically embedded integer orbit.

[Antolín and Ciobanu, Notation 4.7](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
use cyclic shifts to study powers. The [finite window check](GGT/Presentation/PeriodicWindow.lean)
uses one starting point per letter. It detects local geodesicity of all powers
at the chosen scale. [At every scale](GGT/Presentation/StablePowers.lean)
this characterises equality between speed and the written period length.

### Periodic geodesics and self-avoiding walks

[Aubrun and Bitar, Proposition 37 and Theorem 72](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23)
ask how periodic paths reflect infinite order. The
[examples and corrected implications](Mathematics/AperiodicGeodesics.md)
distinguish avoiding repeated vertices from minimising distance.
An infinite-order element gives a [periodic self-avoiding walk](GGT/Presentation/PeriodicWalk.lean).
Groups with finitely many conjugacy classes admit no nonempty periodic
geodesic. [Osin, Corollary 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p01-p.pdf#page=3)
supplies the external existence theorem for a torsion-free example.
[De Cornulier and Tessera, p. 463](https://msp.org/gt/2008/12-1/gt-v12-n1-p11-p.pdf#page=3)
already observe that powers in this example have at most logarithmic length.

### Coxeter length

[Mathlib's simple reflections](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Basic.lean)
are involutions. [Coxeter length and signed word length](Mathematics/CoxeterLength.md)
therefore agree. In type A₂ the distinct reduced expressions sts and tst
land at [the same point on the third sphere](GGTTest/Coxeter/WordLength.lean).

[Dyer, equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion cocycle. [Wall crossings](Mathematics/Walls.md)
recover distance, give integral stable length, and describe lengths of
powers by an eventual linear term with periodic error, even at infinite
rank. In finite rank a [diagram bound](GGT/Coxeter/WallCutoff.lean)
gives a finite straightness test. With decidable equality and a suitable
wall colouring, [two powers suffice to compute speed](GGT/Coxeter/StableEvaluator.lean).

[Dyer, §1.3](https://arxiv.org/pdf/1108.5557#page=3) describes right weak
order. The [rooted graph](Mathematics/ReflectionSides.md) recovers that
order and the sides corresponding to each reflection, at any rank.

[Gaetz and Gao, Proposition 5.1](https://escholarship.org/content/qt0hz0g20z/qt0hz0g20z.pdf#page=12)
identifies the [right weak meet](Mathematics/CoxeterMedians.md) by intersecting
left inversion sets for right-angled systems. We prove this via medians
in the standard Cayley graph and check the failure of intersection in type A₂.

[Antolín and Minasyan, Proposition 3.13](https://arxiv.org/pdf/1111.2448#page=11)
describes parabolic normalisers. In right-angled systems we use the
[single-generator case](GGT/Coxeter/Star.lean) to show that for each
cyclic geodesic the [one-letter count](Mathematics/CoxeterWindows.md)
equals stable length. For all Coxeter systems it is an upper bound.
Compare the power formula for irreducible cyclically reduced graph product
elements of syllable length greater than one in
[Berlai and Ferov, Lemma 11.1](https://arxiv.org/pdf/1806.09926#page=34).
The [right-angled algorithm](GGT/Coxeter/StableReduce.lean) uses the
matrix and works on arbitrary input words.

### Linear growth and ends

[Tointon and Yadin, Theorem 1.2](https://arxiv.org/pdf/1608.03727#page=1)
motivates the [classification by small spheres](Mathematics/LinearGrowth.md).
For infinite finitely generated groups, a linear bound at arbitrarily large
radii forces two ends and virtual cyclicity. Every group of polynomial growth
of degree greater than one is one-ended.

### Finite-index subgroups and lattice growth

[Löh, Corollary 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
and [§5.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140)
connect finite-index subgroups to growth. [How much does a finite-index lattice tell
us about growth?](Mathematics/FiniteIndexGrowth.md) gives a direct proof by rewriting
words. Subexponential growth and polynomial growth of a specified degree each pass
both ways between a group and a finite-index subgroup.

Given a finite-index copy of ℤᵈ, [`GGT.Growth.VirtuallyAbelian`](GGT/Growth/VirtuallyAbelian.lean)
proves two-sided bounds by positive constants times `r ^ d` for every positive
radius and every finite generating family. Given only a finite-index abelian subgroup,
[`GGT.Growth.AbelianSubgroup`](GGT/Growth/AbelianSubgroup.lean) proves the existence of
such a lattice and degree. [`GGT.Amenability.VirtuallyAbelian`](GGT/Amenability/VirtuallyAbelian.lean)
deduces amenability in both cases.

[Löh, Corollary 4.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=117)
extends the comparison to [weakly commensurable groups](Mathematics/Commensurability.md).
A surjective homomorphism with finite kernel is a quasi-isometry for all
finite word metrics. The [free-product example](GGTTest/Exercises/FreeProducts.lean)
shows how amenability can distinguish products of quasi-isometric factors.

### The wallpaper group p4

[Huang, §2.6, Case 2.6.1](https://digicoll.lib.berkeley.edu/record/313094/files/2025Spring_Huang_Siqi.pdf#page=34)
describes the square lattice with quarter-turns. [Seven symmetries, five lattice
points](Mathematics/WallpaperP4.md) explains the difference between counting group
elements and counting images of the origin. [`GGT.Examples.WallpaperP4`](GGT/Examples/WallpaperP4.lean)
proves the translation subgroup has index four and both counts grow quadratically.

[Tidmore, p. 1432](https://ems.press/content/serial-article-files/29893#page=4)
recalls the grid arising from several slopes on a torus. For
[four directions on the square lattice](Mathematics/SquareSlopes.md),
the dual is a four-dimensional grid. In this example the wall distance
can be arbitrarily large even across a single Schreier edge.

### Quasi-isometries and rank

[Löh, Proposition 5.2.4 and Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
relate [growth comparison and lattice rank](Mathematics/QuasiIsometry.md).
For groups with finite-index lattices of ranks `d` and `e`, a quasi-isometric
embedding from the first to the second exists exactly when `d ≤ e`. A quasi-isometry
exists exactly when `d = e`. This includes arbitrary finite generating families.

[Nica, Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12)
identifies the honeycomb dual with the cubic grid. Applying Löh's growth
comparison to [the two layers](Mathematics/HoneycombRank.md) rules out
every quasi-isometric embedding of the dual back into the honeycomb.
This holds for every exact wall representation and basepoint.

[Löh, Remark 4.1.12 and Definition 4.1.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=99)
describe [maps modulo finite distance](Mathematics/QuasiIsometry.md#when-do-maps-have-the-same-effect).
In [QMet](GGT/Metric/QMet.lean) the invertible arrows are exactly the classes of
quasi-isometries. Automorphisms give the quasi-isometry group.

[Druţu and Kapovich, Lemma 9.28 and Proposition 9.32](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
motivate [Rips complexes and close maps](Mathematics/RipsComplex.md).
A coarse Lipschitz bound gives a simplicial map after changing scale.
For two simplicial maps at distance at most $c$, increasing the
target scale by $c$ makes the union of the images of each face a face.

[Druţu and Kapovich, Definition 9.29 and Corollary 9.36](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
lead to [coarse connectedness by chains](Mathematics/RipsChains.md)
and its invariance under quasi-isometry. In
[Exercise 9.40(2)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=321)
a [bound on edges](Mathematics/EdgeBounds.md) controls distances
from the graph metric to the given vertex metric. A three-vertex
path shows why the same bound can fail in the reverse direction.

[Druţu and Kapovich, Definition 8.94 and Example 8.95](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305)
motivate the [two-point distortion test](Mathematics/Distortion.md).
On the nonnegative ray the square root gives a quadratic value from
zero and infinite two-point distortion at every positive radius.
[Davis and Olshanskii, pp. 238–239](https://ems.press/content/serial-article-files/29732#page=2)
explain the [linear lower bound for subgroup distortion](Mathematics/WordDistortion.md).
It holds exactly for infinite subgroups of finitely generated groups
when the subgroup is finitely generated. We compute the exact function
for the standard inclusion of the Heisenberg centre.
[Druţu and Kapovich, Proposition 8.98(4)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=306)
motivates the [finite kernel test](Mathematics/QuotientDistortion.md).
Multiplicative comparison fails precisely when a nontrivial subgroup
maps to the identity. Affine comparison always holds.

[Druţu and Kapovich, Lemma 8.63](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294)
transport [quasi-actions](Mathematics/QuasiAction.md) across quasi-isometries.
We prove preservation of metric properness and coboundedness and test
translation followed by rounding on the integer line.
For [Exercises 8.61–62](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294),
[integer translations on the real line](Mathematics/QuasiActionClass.md)
distinguish every element at each point, yet all represent the identity
in the quasi-isometry group.
[Definition 8.58 and Example 8.59](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293)
lead to a [Rips face criterion](Mathematics/QuasiActionFaces.md).
A single affine rule must work for the identity and every product.
Translation by the square of the index fails this test.

Use [`GGT.Metric.QuasiIsometry`](GGT/Metric/QuasiIsometry.lean) for metric spaces,
[`GGT.Growth.QuasiIsometry`](GGT/Growth/QuasiIsometry.lean) for word growth and
[`GGT.Growth.LatticeMetric`](GGT/Growth/LatticeMetric.lean) for the classification.
The [lattice examples](GGT/Examples/LatticeComparison.lean) distinguish ℤ² from
ℤ³ and compare them with p4.

[Löh and Uschold, sheet 6, exercise 3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=219)
ask if ℤ and the integer cubes are quasi-isometric in the real metric.
[They are not](GGTTest/Exercises/IntegerCubes.lean). On a space quasi-isometric
to ℤ, [some fixed step size](GGT/Metric/IntegerLine.lean) crosses every partition
into two nonempty sets. The [gaps between successive cubes](Mathematics/QuasiIsometry.md#why-the-gaps-between-cubes-matter)
are unbounded.

### General growth types

[Löh, Definitions 5.2.1 and 5.2.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=137)
lead to the [ordered set of growth types](Mathematics/GrowthTypes.md).
[Group.growthType](GGT/Growth/Type.lean) is invariant under quasi-isometry.
[Integer lattices](GGTTest/Exercises/LatticeGrowth.lean) give every natural
monomial degree, including zero. The [first Grigorchuk group](GGTTest/Growth/Type.lean)
has intermediate growth in the sense of exclusion of both other classes.

### Isometric actions on metric spaces

[Löh, Proposition 4.4.1 and Corollary 4.4.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
give [two forms of Švarc–Milnor](Mathematics/MetricSvarcMilnor.md).
The [metric proof](GGT/GroupAction/MetricSvarcMilnor.lean) constructs the
generators from overlaps of enlarged sets. The [topological proof](GGT/GroupAction/ProperSvarcMilnor.lean)
applies to proper cocompact isometric actions on nonempty proper geodesic spaces.
Every orbit map is a quasi-isometry for every finite generating family.

### Riemannian universal covers

[Löh, Corollary 4.4.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
gives the [fundamental group comparison](Mathematics/UniversalCovers.md).
For a given [locally isometric universal cover](GGT/Manifold/UniversalCover.lean)
of a compact base with Riemannian metric upstairs, the fundamental group
is finitely generated and every deck orbit map is a quasi-isometry.

[Löh, Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=120)
gives the [flat and hyperbolic obstructions](Mathematics/ManifoldModels.md).
The [comparison theorems](GGT/Manifold/Models.lean) use the Euclidean,
integer lattice and upper half-space models.

[Löh, Proposition 5.2.14](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=143)
compares [volume growth with word growth](Mathematics/VolumeGrowth.md).
[The equality of growth types](GGT/Manifold/VolumeGrowth.lean) uses closed
balls and normalised Hausdorff measure, at any centre.

[Löh, Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
bounds [growth under maps of nonzero degree](Mathematics/Degree.md).
The [two comparisons](GGT/Degree/Growth.lean) take cohomological orientations
with compatible local representatives and use
[finite index of the induced image](GGT/Degree/FiniteIndex.lean).
The comparison with singular homology remains outside the proof.

[Löh, Corollary 5.2.16](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=145)
uses [exponential volume growth](GGT/Manifold/HyperbolicGrowth.lean) to
exclude nonzero degree maps from sources with polynomial or intermediate
volume growth upstairs. With the point and line included, the
[exact threshold](GGT/Degree/Threshold.lean) is dimension two.
See [the argument and low-dimensional exceptions](Mathematics/HyperbolicDegree.md).

### Commuting actions and uniform lattices

[Löh, Theorem 4.5.6 and Corollary 4.5.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=124)
give a [criterion for quasi-isometry](Mathematics/Couplings.md) in terms of
commuting actions. [Group.dynamic_criterion](GGT/GroupAction/DynamicCriterion.lean)
covers both set-theoretic and topological couplings. [Uniform lattices](GGT/GroupAction/UniformLattice.lean)
in one locally compact group are quasi-isometric if both are finitely generated.

### Graph distances and periodic graphs

[Löh, Definition 4.3.6 and Propositions 4.3.8–9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=108)
give the [geometric realisation of a graph](Mathematics/GraphRealisation.md).
[Unit edges](GGT/Metric/GraphIntervals.lean) preserve vertex distances and
give a [geodesic metric](GGT/Metric/GraphGeodesic.lean). Every quasi-geodesic
space admits a [geodesic model](GGT/Metric/GeodesicModel.lean) this way.

[Löh, Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=111)
motivates the [graph case of Švarc–Milnor](Mathematics/PeriodicGraphs.md).
For a connected locally finite graph with finitely many vertex orbits and a finite
stabiliser at the chosen vertex, the acting group is finitely generated and its
orbit map is a quasi-isometry. A rank-`d` lattice action with these properties
gives polynomial growth of degree `d` for the whole graph.

Use [`GGT.GroupAction.SchreierMetric`](GGT/GroupAction/SchreierMetric.lean) for
Cayley and Schreier distances, [`GGT.GroupAction.SvarcMilnor`](GGT/GroupAction/SvarcMilnor.lean)
for the orbit map and [`GGT.Growth.Graph`](GGT/Growth/Graph.lean) for vertex counts.
The [periodic line](GGT/Examples/PeriodicLine.lean) has two vertex orbits.

### Coordination sequences

[Baake and Grimm, Figure 1 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=4)
compare two [root graphs](Mathematics/RootGraphs.md) on the same lattice.
The A₂ graph has exactly 6n sites at each positive distance n. The G₂
coordinate check uses Mathlib's twelve roots. [Tests](GGTTest/Crystallography/RootGraphs.lean)
enumerate both graphs through radius five.
[Bacher, de la Harpe and Venkov, Proposition 5(i)](https://aif.centre-mersenne.org/item/10.5802/aif.1689.pdf#page=31)
give the G₂ length. A [three-layer count](Mathematics/G2Shell.md) proves the
formula of [Baake and Grimm, p. 5](https://arxiv.org/pdf/cond-mat/9706122#page=5)
for every positive distance n in G₂. There are 18n − 6 sites.

[Inoue and Nakamura, Definition 2.2](https://alco.centre-mersenne.org/item/10.5802/alco.367.pdf)
motivate the [periodic net model](Mathematics/PeriodicNets.md). The
[distance layers](GGT/Graph/BreadthFirst.lean) enumerate each reachable
vertex at its least distance, including sites in other translation orbits.
[Graf and Porta, equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
supply the two-site honeycomb example.
[Nakamura et al., Example 3.2](https://journals.iucr.org/a/issues/2021/02/00/pl5008/index.html)
give the [coordination sequence](Mathematics/HoneycombShell.md).
From any site there are exactly 3n sites at each positive distance n.
[Jacko and Jendrol’, Theorem 1.1](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=2)
give the distance chromatic numbers at one and two. We use
[parity colours](Mathematics/HoneycombFaces.md) to show that the
largest Rips faces at those scales have two and four sites respectively.

### Free groups

[Löh, Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55)
and [§5.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
give the route from [reduced words to growth](Mathematics/FreeGroups.md).
[`GGT.FreeGroup.CayleyTree`](GGT/FreeGroup/CayleyTree.lean) identifies word length
with reduced length and proves the free basis gives a tree. The
[exact counts](GGT/FreeGroup/Growth.lean) bound ball sizes in every group generated
by the same number of letters. [`GGT.FreeGroup.Obstruction`](GGT/FreeGroup/Obstruction.lean)
rules out quasi-isometric embeddings of nonabelian free groups of finite rank into
finitely generated groups of subexponential growth.

[Riley’s first-letter argument](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=4)
gives a separate [obstruction to free subgroups](GGT/FreeGroup/Nonamenable.lean).
No nonabelian free group embeds as a subgroup of an amenable group.
The proof uses [transport of invariant probabilities](GGT/Amenability/InvariantProbability.lean).
See the [examples](GGTTest/FreeGroup/Nonamenable.lean) for free actions and slow growth.

### Free subgroups from actions

[Löh, Example 3.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=84)
uses two shears to find a free subgroup. [Ping-pong](Mathematics/PingPong.md)
explains the disjoint-domain criterion for powers, the integral vector argument
and the resulting nonamenability of SL₂(ℤ). Import
[`GGT.FreeGroup.PingPong`](GGT/FreeGroup/PingPong.lean) for the general criterion.

### Tree geometry and expansion

[Löh, Proposition 6.2.17](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=173)
motivates the [tree geometry proofs](Mathematics/Trees.md). We work on vertices.
[Projection onto convex sets](GGT/Tree/Projection.lean) gives a unique median,
and the [Gromov product](GGT/Tree/Hyperbolicity.lean) measures the distance to it.
The standard free-group metric satisfies the zero-error inequality. For simultaneous
steps on ℤᵈ with `d ≥ 2`, [no fixed error suffices](GGT/Examples/LatticeHyperbolicity.lean).

[Riley, pages 5–7](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=5)
motivates the [boundary estimate](GGT/Tree/Expansion.lean). In a locally finite tree
of minimum degree at least `k + 2`, every finite vertex set has at least `k` times
as many distinct outside neighbours. The [rank-two free tree](GGT/FreeGroup/Expansion.lean)
gives `k = 2`. Already at `k = 1`, the [matching example](Mathematics/Trees.md#can-two-copies-of-the-tree-fit-within-one-step)
gives a bijection from two copies of the vertices onto one with displacement at most one.

### Median graphs

[Cashen, Definition 1.3.1, p. 179](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=179)
asks for a unique vertex on shortest routes between all three pairs.
[Graph medians](Mathematics/Medians.md) explains why trees and their
[Cartesian products](GGT/Metric/MedianProduct.lean) have this property.
Given wall coordinates recovering distances in a connected graph,
[`IsWallMap.isMedianGraph_iff`](GGT/Metric/WallMedian.lean) reduces existence
to closure under coordinatewise majority. The [six-cycle](GGT/Examples/MedianCycle.lean)
has exact wall distances but misses the majority of three alternate vertices.

[Cashen, Propositions 1.3.21 and 1.3.23](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185)
motivate [projection to nonempty convex sets](Mathematics/Gates.md) in median
graphs. Gates are unique nearest points and projection is nonexpansive.
An [embedding test](GGT/Metric/ProductEmbedding.lean) for maps into Cartesian
products explains how a line can turn a corner in the grid and still
preserve all distances.

[Dress and Scharlau, §2, pp. 115–117](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0034/PPN356261603_0034.pdf#page=125)
give the argument for [projecting one gated set onto another](Mathematics/GateImage.md).
On a connected graph three projections give the ambient gate to the image.
Two suffice inside the target. A five-vertex example distinguishes the domains.
This also yields [Cashen's boundary convexity lemma](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=193)
for halfspaces in median graphs.

[Cashen, Lemmas 1.3.45–46](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=193)
identify [edges at a vertex](Mathematics/IncidentWalls.md) of a median graph
with the minimal proper halfspaces containing that vertex.
[Cashen, proof of Proposition 1.3.47](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=195)
shows how [opposite edges of squares](Mathematics/SquareWalls.md)
recover the relation of crossing the same wall.

[Behrstock, Hagen and Sisto, proof of Lemma 2.6](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=15)
identify the hyperplanes crossing the projected set. With exact wall
coordinates [two projections suffice from any input](Mathematics/GateImageWalls.md)
whenever both steps exist. The five-vertex graph admits no such coordinates.

[Nica, §4](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7)
motivates the [dual graph](Mathematics/WallDual.md) of consistent side
choices differing finitely from a base vertex. For connected graphs
with exact wall coordinates, the principal
map preserves distance and the dual graph is median. The six-cycle
acquires two opposite corners of a cube.

[Behrstock, Hagen and Sisto, §2.1](https://msp.org/gt/2017/21-3/gt-v21-n3-p06-p.pdf#page=13)
describe [the walls crossed to a gate](Mathematics/GateWalls.md). In a
connected graph with exact wall coordinates, projection to a chosen side
shows that the finite-change dual adds no vertices exactly when the graph is median.

[Chen, Poulin, Tao and Tserunyan, Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=19)
motivate comparing [choices of sides with ends](Mathematics/WallEnds.md). In a
locally finite median graph with exact wall coordinates, the consistent choices
unrealised by vertices map onto the graph ends. The map is bijective exactly
when each label has a finite set of vertices meeting all its crossing edges.

[Ovchinnikov, Lemmas 5.1–5.2](https://arxiv.org/pdf/0704.0010#page=14)
identify the cuts behind the coordinates. [Changing labels](Mathematics/BoundaryCoordinates.md)
preserves consistent choices on a connected graph with exact wall maps.
For boundary choices the comparison preserves finite sectors and, in a
median graph, the associated ends.

[Nica, §4](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=7)
counts complementary sides in pairs. On the same connected graph,
changing exact labels and the base vertex gives an
[isomorphism of the dual graphs](Mathematics/DualRelabel.md).
It fixes the copy of the original graph and compares the two added
corners for the six-cycle.

[Nica, Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12)
identifies the [honeycomb dual](Mathematics/HoneycombDual.md) with the
cubic grid. We match the periodic moves to
[Eppstein's two layers](https://arxiv.org/pdf/0807.2218#page=2) and
prove the distance formula. For any finite number of coordinates
at least three, the finite-change dual of the two layers recovers
the entire integer grid.

[Nica, Proposition 4.9](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10)
gives generation by medians. In the [honeycomb dual](Mathematics/HoneycombOrbits.md)
each grid point is a median of three nearest sites even though their distance
from the point can be arbitrarily large. The coordinate sum classifies
cell translation orbits.

[Bandelt, Chepoi and Eppstein, after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10)
recall how two halfspaces at a time detect [median closure](Mathematics/MedianClosure.md).
The criterion applies to infinite median graphs. In four coordinates we give
an example requiring two rounds of medians.

For [four slopes on the square lattice](Mathematics/SquareRadius.md),
the same halfspace test bounds the distance needed to generate a given
vertex. One triple attains the bound, but three nearest sites suffice
only when the vertex is itself a site.

[The proof of ten Cate's Proposition 3.1](https://arxiv.org/pdf/2609.08961#page=9)
suggests how to combine pair witnesses. We compute the
[sharp number of requests](Mathematics/MedianDepth.md) that can always
be met after a given number of median rounds.
[Bowditch, Example 11.5](https://bhbowditch.com/papers/median-algebras.pdf#page=113)
identifies the [boundary of the cube](Mathematics/CubeEnd.md) with
infinite subsets. The graph has one end when there are infinitely many
labels. Meeting its components can miss whole sectors.

[Bürger and Kurkofka, Part III, preprint Lemmas 3.5–3.6](https://arxiv.org/pdf/2004.00592#page=12)
describe [contraction of finite connected sets](Mathematics/Contraction.md).
It preserves ends, approach by subsets and domination, even in infinite
degree. Combining the component tests with
[Bowditch's Lemma 11.12.2](https://bhbowditch.com/papers/median-algebras.pdf#page=113)
identifies [undominated ends](Mathematics/Undominated.md) as precisely
those for which every approaching set meets all sectors of some
boundary choice over the end in a median graph.

[Fioravanti, proof of Lemma 4.17](https://arxiv.org/pdf/1708.01005#page=30),
gives the halfspace rule for [projection at infinity](Mathematics/GateEnd.md).
A nonprincipal image determines the same ambient end. In locally finite
median graphs, every boundary choice stays nonprincipal exactly when
[all gate fibres are finite](Mathematics/GateFibres.md).

[Bürger and Kurkofka, Part I, §3](https://doi.org/10.1002/jgt.22706),
describe dispersed sets. A gate fixes a [single end](Mathematics/LocalGate.md)
exactly when no individual fibre approaches it. Compare
[Lyons and Peres, Exercise 7.5](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259),
for the [product test](Mathematics/FactorGate.md) and
[Krön, Example 5](https://arxiv.org/pdf/math/0010033#page=12),
for a precedent to the [star product](Mathematics/StarProduct.md).
There a gate moves every vertex by at most one step and sends each
nonprincipal choice to a nonprincipal choice. It fails to fix the
unique vertex end.

[Krön, §§5 and 7](https://arxiv.org/pdf/math/0010033#page=9) compares
proper metric ends under quasi-isometry. We prove a bijection on
[compatible components outside balls](Mathematics/BallEnd.md).
A vertex end is [fixed by every bounded move](Mathematics/BallEscape.md)
exactly when undominated. Compare [Bürger and Kurkofka I, Lemma 2.6](https://arxiv.org/pdf/2004.00594#page=6)
for the ray criterion credited to Carmesin. The [star products and the
complete graph](Mathematics/StarBall.md) show that a vertex end can have
zero, one or two ball directions above it.

[Genevois, proof of Proposition A.2](https://arxiv.org/pdf/1610.07791#page=54),
relates wall choices to geodesic rays under countability assumptions.
For median graphs with exact wall coordinates, the
[map to ball directions](Mathematics/WallBall.md) has image exactly
the directions containing [geodesic rays](Mathematics/Visible.md)
from the basepoint, with no countability restriction.
[Bandelt and van de Vel, Proposition 2.2](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
give the [simplex graph construction](Mathematics/Simplex.md).
A [chain of growing cliques](Mathematics/CliqueChain.md) gives a
median graph with a ball direction and no wall boundary.

[Krön and Möller, Example 3.12](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=12),
give a strip with a metric end and no quasi-geodesic. Compare two
median graphs. The [interval cliques](Mathematics/CliqueSpeed.md)
give a quasi-isometric embedding of the natural numbers reaching
a direction with no geodesic from the empty clique. In the
[layer example](Mathematics/Sublinear.md) a ball direction exists
but every bounded-step sequence escaping all balls has sublinear
distance from the root.

[Seward, Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7),
uses graph powers for Hamiltonian paths. We compare
[adding selected edges](Mathematics/Shortcuts.md) with taking a
[full graph power](Mathematics/GraphPower.md). A direction becomes
geodesically visible after suitable bounded additions exactly when
it admits a quasi-isometric ray. Full powers preserve geodesic
visibility in both directions.

[Buckley and Falk, §2](https://archive.maths.nuim.ie/staff/sbuckley/Papers/CAT0_natural.pdf#page=3),
recall the assignment of ends to Gromov sequences.
In [modular graphs](https://arxiv.org/pdf/1409.3892#page=23)
with finite intervals, [Gromov sequences](Mathematics/ProductRay.md)
reach exactly the directions with geodesic rays. Applying
[Gouëzel's finite stability comparison](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=73)
to successive prefixes gives [two-sided control of infinite rays](Mathematics/MorseRay.md)
under a uniform thin-triangle bound. In particular quasi-isometries
between hyperbolic median graphs preserve geodesic visibility.

Following [Buckley and Falk](https://archive.maths.nuim.ie/staff/sbuckley/Papers/CAT0_natural.pdf#page=3),
take the equivalence generated by joint divergence of mixed products.
Each [Gromov boundary class](Mathematics/ProductBoundary.md) in a
modular graph with finite intervals contains a geodesic ray from the
basepoint. Compare [Buckley and Kokkendorff, Theorem 2.2(b)](https://mural.maynoothuniversity.ie/id/eprint/1571/1/SBFloyd.pdf#page=8).
Using [Gouëzel's product comparison](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105)
as a guide, we show that [transport of boundary classes](Mathematics/BoundaryMap.md)
under quasi-isometric embeddings into graphs with thin triangles
commutes with taking ball directions.

[Beyrer and Fioravanti's product formula](https://arxiv.org/pdf/1810.08087#page=18)
counts shared separating labels. In any median graph with exact wall
coordinates [wall choices map onto Gromov classes](Mathematics/WallClass.md).
Compare [Oyakawa, Lemma 5.3](https://arxiv.org/pdf/2509.04613v2#page=21),
for the hyperbolic case. With $C$-thin triangles,
[choices in a common fibre](Mathematics/WallFibre.md) differ on at most
$C$ labels. The fibre can still be infinite.

For [Cashen's gates](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185)
in graphs with uniformly thin triangles, [unbounded projection](Mathematics/GateSequence.md)
of a Gromov sequence is equivalent to having a representative in
the target. Under [Fioravanti's projection rule](https://arxiv.org/pdf/1708.01005#page=30)
the same criterion detects [surviving wall choices](Mathematics/GateClass.md)
in that class for median graphs with exact wall coordinates.

For [quasiconvex subsets](Mathematics/Quasiconvex.md) in these
hyperbolic graphs, a [detour estimate after Gouëzel](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=66)
lets us test the class with [approximate nearest choices](Mathematics/CoarseProjection.md).
Compare [Dey and Kapovich, Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
for accumulation in hyperbolic groups. The [image comparison](Mathematics/LimitSet.md)
for quasi-isometric embeddings into hyperbolic graphs applies to
representatives in arbitrary subsets.

[Minasyan, Lemma 9.1 after Swenson](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=48),
motivates a [common neighbourhood test](Mathematics/LimitIntersection.md)
for two quasiconvex subsets. For quasiconvex subgroups in a
hyperbolic Cayley graph with a finite generating family,
[the intersection carries every common class](Mathematics/SubgroupLimit.md).
See also [Short's intersection property as stated by Minasyan](https://www.personal.soton.ac.uk/am4x07/rs/pdfthesis.pdf#page=19)
for quasiconvexity defined using every shortest path.

In locally finite connected graphs a [Gromov subsequence
and a ray](Mathematics/ProperRay.md) can be extracted from any
unbounded sequence. See [Buckley and Kokkendorff, proofs of
Theorems 2.1(b) and 2.2(b)](https://mural.maynoothuniversity.ie/id/eprint/1571/1/SBFloyd.pdf#page=12)
and compare
[Hull, Proposition 6.8](https://homepages.math.uic.edu/~mbhull/hyperbolic%20lecture%20notes.pdf#page=32).
With uniformly thin triangles this gives a version of
[Dey and Kapovich, Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
for [arbitrary inputs](Mathematics/Accumulation.md).
For quasiconvex subgroups of hyperbolic groups the criterion
tests [infinite intersection](Mathematics/InfiniteIntersection.md)
by unbounded projection of the first subgroup onto the second.

[Bowditch, §15](https://msp.org/pjm/2018/293-1/pjm-v293-n1-p01-s.pdf#page=70),
describes [coarse intersection](Mathematics/CoarseMeet.md) for two sets.
We give a criterion for families and transport it under quasi-isometric
embeddings for nonempty families. In finitely generated groups, compare
[Mosher, Sageev and Whyte, Lemma 2.2](https://arxiv.org/pdf/math/0405237#page=16),
for subgroups. For finitely many [left cosets](Mathematics/CosetIntersection.md)
the intersection of their stabilisers represents the coarse intersection.
Matching a nonempty finite family at finite Hausdorff distance preserves
infinitude of that intersection.

[Dixon, Examples 1 and 2](https://doi.org/10.1017/S0004972700034055)
motivate an [intersection test](Mathematics/RootedMedians.md) for connected
Cayley graphs with exact wall coordinates empty at the identity.
In the dihedral group of order eight, the three reflections from Example 2
give a cube. The generator list in Example 1(iii) gives an odd closed walk.

[Ovchinnikov, Theorem 3.4](https://arxiv.org/pdf/0704.0010#page=9)
supplies the idea for [recovering coordinates from edges](Mathematics/MedianTest.md).
From exact neighbour lists and a root the tests decide whether a finite
graph embeds isometrically in a cube and whether it is median.
Every median graph, even an infinite one, admits these coordinates.

### Hyperbolicity and changes of generators

[Gouëzel, pp. 59–60](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=59)
motivates the [thin triangle argument](Mathematics/Hyperbolicity.md). With Gromov
product error δ, every vertex on a shortest walk lies within 4δ of one of the
other two chosen sides. The [integer ladder](GGTTest/Tree/ThinTriangles.lean)
has optimal product error one. Estimating
[distance to the opposite side](GGT/Metric/TriangleSide.lean) costs up to an
extra half-step, attained by a triangle in a complete graph.
[The converse](GGT/Metric/Rips.lean) gives product error `3C + 1` from
`C`-thin triangles. This rules out uniform thinness for the
[lattice cube graphs](GGT/Examples/LatticeTriangles.lean) in rank at least two.
[Hensel, Przytycki and Webb, Lemma 4.3](https://arxiv.org/pdf/1301.5577#page=4)
motivates the [exponential lower bound on detours](GGT/Metric/Detour.lean).

[Gouëzel, §11 and p. 85](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=68)
motivates the [discrete Morse lemma and its applications](Mathematics/Morse.md).
The [graph proof](GGT/Metric/Hyperbolicity.lean) pulls hyperbolicity back along
quasi-isometric embeddings. [Löh, §6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174)
gives the [group criterion](GGT/Metric/WordHyperbolic.lean). Any finite generating
family tests `Group.WordHyperbolic`. One can also use a
[geometric action on a graph](GGT/GroupAction/Hyperbolicity.lean).

Finite-rank free groups are hyperbolic. Among finitely generated
[virtually abelian groups](GGT/Examples/HyperbolicLattices.lean) exactly the
virtually cyclic ones are hyperbolic. In particular p4 fails. No higher-rank
integer lattice embeds quasi-isometrically into a word-hyperbolic group.
See the [tests with arbitrary generators](GGTTest/Tree/WordHyperbolic.lean).
[Actions on Bass–Serre trees](GGT/BassSerre/Hyperbolicity.lean) give hyperbolicity
of amalgams of two finite groups and HNN extensions with finite base.

### Ends of graphs and groups

[Druţu–Kapovich, Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
motivate [counting ends by finite cuts](Mathematics/Ends.md).
[Quasi-isometries](GGT/Ends/QuasiIsometry.lean) of connected locally finite graphs
induce bijections on Mathlib's graph ends. For any finite generating family,
the [rank-one integer lattice](GGT/Examples/LineEnds.lean) has two ends and the
[free group of finite rank at least two](GGT/FreeGroup/Ends.lean) has uncountably many.
[Kurkofka and Pitz, §2.1](https://arxiv.org/pdf/2111.12670#page=4)
give the [topology on ends](Mathematics/EndTopology.md). The bijections
are homeomorphisms, a graph version of
[Druţu and Kapovich, Proposition 9.18](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).
[Lyons and Peres, p. 242](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=259)
count infinite components after finite vertex deletions. For connected
locally finite graphs [the supremum equals the end count](Mathematics/CountingEnds.md)
with all infinite cardinalities identified, as in
[Cameron, §9, p. 15](https://vlsicad.eecs.umich.edu/BK/SAUCY/papers/Cameron2001.pdf#page=15).

[Woess, §21.A](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246)
motivates the [trichotomy for ends](Mathematics/Ends.md#how-many-ends-can-there-be).
Infinite connected locally finite graphs with finitely many vertex orbits have
[one, two or uncountably many ends](GGT/Ends/Hopf.lean). This includes Cayley
graphs of infinite groups with a finite generating family.
[Druţu and Kapovich, Theorem 9.22(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=315)
gives the [Cantor space conclusion](Mathematics/CantorEnds.md) for groups.
We prove it for connected locally finite graphs with finitely many
vertex orbits and three distinct ends.
For [branching trees](Mathematics/TreeCantor.md) we treat
[Druţu and Kapovich, Exercise 9.21](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314)
without a group action. It suffices that the tree be infinite and locally
finite with degree at least three outside a finite set.

[Lyons and Peres, Exercise 7.3 and Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf)
motivate [counting disjoint cuts](Mathematics/EndExpansion.md). Under the same
graph hypotheses, three distinct ends imply [positive vertex expansion](GGT/Ends/Expansion.lean).
This applies to every finite generating family of a group with infinitely many ends.

[Behrstock, Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8)
characterises [two-ended groups](Mathematics/TwoEnds.md) as infinite virtually
cyclic groups. The [index of a cyclic subgroup](GGT/Ends/Nested.lean) can be
read off from the gap between two nested translates of an end component.

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Theorem 32](https://people.tamu.edu/~grigorch/publications/zCGH.pdf#page=19)
motivates the [doubling and matching argument](Mathematics/Doubling.md).
For finitely generated groups with multiple ends,
[amenability is equivalent to having two ends](GGT/Amenability/Ends.lean).

[Scott and Swarup, §2](https://numdam.org/item/AST_2003__289__R1_0.pdf#page=25)
recall the [almost invariant subset criterion](Mathematics/Ends.md#testing-one-end-with-subsets).
Use [`Group.OneEnded`](GGT/Ends/OneEnded.lean) for a statement independent
of the finite generating family and the [finite-cut criterion](GGT/Ends/InfiniteComponents.lean)
for a connected locally finite graph.

[Woess, §21](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=245)
gives the [Cartesian product](GGT/Ends/BoxProd.lean) example. We prove that
two infinite connected graphs give a one-ended product even without local
finiteness. [Direct products of infinite groups](GGT/Ends/Prod.lean) have
one end for every finite generating family. This includes
[integer lattices of rank at least two and their finite extensions](GGT/Examples/LatticeEnds.lean).

### Automorphisms and Bass–Serre trees

[Figà-Talamanca and Nebbia, Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7)
classifies [tree automorphisms](Mathematics/TreeAutomorphisms.md). An automorphism
fixes a vertex, inverts an edge or translates a line. The [axis](GGT/Tree/Axis.lean)
is exactly the set of minimum displacement. These results allow infinite degrees.

[*Groups acting on trees*, Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
motivate the [coset tree construction](Mathematics/BassSerre.md). Use
[`GGT.BassSerre.FreeProduct`](GGT/BassSerre/FreeProduct.lean) for ordinary free
products and [`GGT.BassSerre.Amalgam`](GGT/BassSerre/Amalgam.lean) for pushouts.
The [action results](GGT/BassSerre/Action.lean) include conjugating a finite
subgroup into a factor. For [amalgams of finite groups](GGT/BassSerre/Ends.lean)
the two indices determine whether there are zero, two or uncountably many
[ends](Mathematics/BassSerre.md#what-the-tree-gives-back). In particular
`C₂ * C₂` has two ends and `C₂ * C₃` has uncountably many.

[The infinite-factor case](Mathematics/BassSerre.md#when-the-factors-are-infinite)
uses the [one-orbit criterion](GGT/Ends/Commensurated.lean). An infinite
finitely generated first factor and two proper finite-index inclusions
give [one end](GGT/BassSerre/Ends.lean).

[Koberda, sketch of Theorem 15.3.2](https://par.nsf.gov/servlets/purl/10421578#page=15)
motivates [gluing one-ended groups](Mathematics/BassSerre.md#gluing-over-an-infinite-subgroup).
Two [one-ended generating subgroups](GGT/Ends/Gluing.lean) with infinite
intersection give a one-ended group. This covers [amalgams](GGT/BassSerre/AmalgamOneEnd.lean)
even when the common subgroup has infinite index in each factor.

[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5)
gives the [HNN tree](Mathematics/HNN.md). Its [neighbours](GGT/BassSerre/HNNIncidence.lean)
correspond to the two coset spaces at the base vertex. The
[stable letter](GGT/BassSerre/HNNAction.lean) translates a line by one edge.
For a [finite base group](GGT/BassSerre/HNNEnds.lean), the extension has
two ends if both associated subgroups equal the base and uncountably many
otherwise. For the trivial base group the [line is the whole tree](GGTTest/BassSerre/HNN.lean).

[Conner and Mihalik, Proposition 4.1](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=8)
gives [one end from a subgroup](Mathematics/Commensurated.md) of infinite
index meeting every conjugate in an infinite set, assuming the subgroup
is finitely generated. This covers [HNN extensions](GGT/BassSerre/HNNEnds.lean)
of an infinite finitely generated base when both associated subgroups
have finite index in the base.

[Peterson and Thom, §5.1](https://math.vanderbilt.edu/peters10/petersonthom.pdf#page=18)
define [q-normality](GGT/Ends/QNormal.lean). Our [HNN application](GGT/BassSerre/HNNOneEnd.lean)
gives one end when the base has one end and the associated subgroups
are infinite, including [two distinct axes in the plane](GGTTest/BassSerre/Gluing.lean).

[Martínez-Pedroza and Wise, Lemma 2.2](https://msp.org/agt/2011/11-1/agt-v11-n1-p12-s.pdf#page=5),
prove that distinct vertices have finite common stabiliser in a
fine graph with finite edge stabilisers. Keeping the edge assumption,
[one finite interval](Mathematics/VertexStabilizers.md) suffices
for its two distinct endpoints. Applied to
[Yang's HNN tree, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5),
this gives a [converse](Mathematics/HNNOverlap.md). The base is
q-normal exactly when the associated subgroup is infinite.
For a one-ended base this also characterises one-ended extensions.

[Abbott and Martínez-Pedroza, Lemma 4.6](https://arxiv.org/pdf/2404.16628#page=16),
compare infinite intersections for quasi-isometries of pairs.
For finitely generated groups a quasi-isometric embedding
[preserves and reflects q-normality](Mathematics/QNormalMap.md)
when every left coset of the chosen subgroup on either side has a
match on the other. The distance bound may depend on the match.

[Martínez-Pedroza and Sánchez Saldaña, Proposition 2.16](https://arxiv.org/pdf/2012.10494#page=8),
compare the subgroups themselves for quasi-isometries of pairs.
Under a quasi-isometric embedding between finitely generated groups,
[a single matched pair of cosets](Mathematics/CosetGeometry.md)
transfers finite generation and, when the subgroups are finitely
generated, gives a quasi-isometry for their own word metrics.
With matches covering both sides, a one-ended q-normal subgroup of
the source therefore gives one end for the target group.

[Mosher, Sageev and Whyte, Corollary 2.4](https://arxiv.org/pdf/math/0405237#page=17),
identify [finite relative index](Mathematics/CoarseIndex.md) with coarse
containment. [Conner and Mihalik, Corollary 2.4](https://cdn.vanderbilt.edu/t2-my/my-prd/wp-content/uploads/sites/3054/2019/01/Commensurated2.pdf#page=6),
characterise commensuration by distances to cosets. To transfer it
under a quasi-isometric embedding, covering the target cosets suffices.
Using [Yang's two families of neighbours](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5),
an [HNN base](Mathematics/HNNIndex.md) is commensurated exactly when
both associated subgroups have finite index. Matching the endpoints
of the standard edge in order tests finiteness of each index separately.

[Abbott and Martínez-Pedroza, Theorem 3.9](https://arxiv.org/pdf/2404.16628#page=11),
study finite index inside the commensurator. For a quasi-isometric
embedding, suppose the source subgroup has this property and every
target coset has a selected match. The target subgroup has it exactly
when [each source coset has finitely many partners](Mathematics/MatchFibres.md).
The horizontal inclusion in a product shows why this condition matters.

[Hruska and Wise, Definition 4.1](https://msp.org/gt/2009/13-4/gt-v13-n4-p03-s.pdf#page=16),
count cosets whose stabilisers have infinite common intersection
or infinite intersections in pairs. Both [height and width](Mathematics/HeightWidth.md)
scale exactly. In a fixed ambient group, passing to a subgroup of
index $d$ multiplies each count by $d$.

[Abbott and Martínez-Pedroza, Lemmas 5.4–5.6](https://arxiv.org/pdf/2404.16628#page=22),
compare height and width by passing to commensurators. For a
quasi-isometric embedding matching every coset on both sides,
[the counts agree after dividing by the respective indices](Mathematics/HeightComparison.md)
when both subgroups have finite index in their commensurators.
Each match may have its own Hausdorff bound.

[Forester, §4](https://math.ou.edu/~forester/papers/lattices10.pdf) describes
the [Baumslag–Solitar tree](Mathematics/BaumslagSolitar.md). For nonzero
integer exponents its degree is `|m| + |n|`. The group always has one end.
For `BS(1,q)` with `q ≥ 2`,
[short words for powers](GGT/Growth/PowerConjugation.lean) give
[exponential growth and cyclic distortion](GGT/Examples/BaumslagSolitarGrowth.lean).
The [examples](GGTTest/Examples/BaumslagSolitar.lean) distinguish the two
edge stabilisers in `BS(2,3)`.

[Calegari, Theorem 2.1](https://math.uchicago.edu/~dannyc/courses/3manifolds_2014/3_manifolds_notes.pdf#page=7)
gives Stallings' theorem. We prove the [splitting-to-ends direction](Mathematics/Splitting.md)
for [proper amalgams and HNN extensions](GGT/BassSerre/Splitting.lean)
over finite groups. The [tree proof](GGT/Tree/Splitting.lean) allows infinite degrees.
[Löh, Theorem 8.2.14](https://www.math.uni.wroc.pl/~swiatkow/_dydaktyka/ggt/ggt_book_draft_clara_loh.pdf#page=278)
gives the index conditions. The [exact counts](Mathematics/Splitting.md#exact-counts)
distinguish two from uncountably many ends, including infinite vertex groups.


### Amenability of actions

[Ceccherini-Silberstein, Grigorchuk and de la Harpe, Theorems 7 and 25](https://people.tamu.edu/~grigorch/publications/zCGH.pdf)
supply the [Følner criterion and Tarski alternative](Mathematics/Foelner.md).
For an arbitrary group action, an invariant finitely additive probability
exists precisely when finite sets can have arbitrarily small relative
boundary for every finite family of moves. The [equivalent test](GGT/Amenability/Foelner.lean)
excludes a paradoxical decomposition.

[Theorems 32 and 51 of the same paper](https://arxiv.org/pdf/1603.04212)
give the [geometric criterion](Mathematics/Doubling.md#the-geometric-criterion).
For a nonempty transitive action of a finitely generated group,
[nonamenability is equivalent to positive vertex expansion](GGT/Amenability/Geometric.lean)
of its simple Schreier graph.

[Druţu and Kapovich, Propositions 8.90–91](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=303)
compare [a finite set and its vertex boundary](Mathematics/Isoperimetry.md)
in a Cayley graph. The [Correia and Troyanov count](https://arxiv.org/pdf/2308.15376#page=9)
works with the inner or the outer vertex boundary. A ball of radius r with
at least twice the size of the set gives a bound with factor 2r.
[Druţu and Kapovich, Corollary 8.93](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=304)
gives [power and logarithmic bounds](Mathematics/BoundaryGrowth.md).
Lower growth estimates suffice for both boundary conventions. Examples
include the integral Heisenberg group and restricted wreath products.

[Revised Proposition 38](https://arxiv.org/pdf/1603.04212#page=22)
gives [quasi-isometry invariance of amenability](Mathematics/Doubling.md#quasi-isometry-invariance)
for finitely generated groups. A [ray of binary words](GGT/Examples/LayeredRay.lean)
illustrates why the general metric result needs uniform ball bounds.

[Whyte, Theorem 2](https://arxiv.org/pdf/math/9704202#page=2)
gives a [nearby bi-Lipschitz bijection](Mathematics/Bilipschitz.md) for
each quasi-isometry between nonamenable finitely generated groups. We also
prove the general metric version and check the obstruction on the integers.

[Whyte's corollary](https://arxiv.org/pdf/math/9704202#page=2)
allows [changing a nonamenable free factor](Mathematics/Bilipschitz.md#changing-a-free-factor)
up to quasi-isometry. The underlying construction extends bi-Lipschitz
bijections on both factors to their free products.

[Schneider, proof of Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=5)
gives a [criterion using maps with prescribed fibre size](Mathematics/RegularForests.md).
For each multiplicity of at least two, such a map with bounded displacement
exists exactly when the finitely generated group is nonamenable.

[Schneider, Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4)
gives the [regular forest criterion](Mathematics/RegularForests.md#regular-spanning-forests)
for nonamenability of groups and transitive actions with a finite generating family.

[Schneider, Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6)
gives the [geometric von Neumann theorem](Mathematics/RegularForests.md#the-geometric-von-neumann-theorem).
A finitely generated group is nonamenable exactly when its underlying word
metric space admits a translation-like action of the free group of rank two.

[Seward, Lemma 3.1 and Corollary 3.2](https://arxiv.org/pdf/1104.1231#page=7)
characterise [transitive translation-like actions of the integers](Mathematics/DoubleRays.md).
For a finitely generated group this is equivalent to a Hamiltonian double
ray in some Cayley graph for a finite generating set.

[Seward, necessity in Theorem 3.3](https://arxiv.org/pdf/1104.1231#page=8)
gives the [two-end obstruction](Mathematics/DoubleRays.md#an-obstruction-from-ends).
We prove a general surjection on ends for proper, coarsely onto maps
with bounded steps between connected locally finite graphs.

[Valette, Theorem 2.3](https://users.fuw.edu.pl/~psoltan/pdf/Affine%20isometric%20actions%20on%20Hilbert%20spaces%20and%20amenability.pdf#page=6)
motivates our [finite Reiter criterion](Mathematics/Reiter.md) for group actions.
An invariant probability exists exactly when finitely supported real unit vectors
can have arbitrarily small ℓ² displacement under any prescribed finite set of moves.
[Reiter.lean](GGT/Amenability/Reiter.lean) proves the converse by comparing two
copies of the support.

### Amenable extensions

[Juschenko, Nekrashevych and de la Salle, Proposition 2.3](https://web.ma.utexas.edu/users/juschenko/files/Juschenko-Nekrashevych-Salle.pdf#page=3)
gives the [stabiliser criterion](Mathematics/Extensions.md). An amenable action
with amenable stabilisers implies amenability of the group. For a surjection
it suffices to check the kernel and target, as in the
[Heisenberg example](GGT/Examples/HeisenbergAmenability.lean).

[Juschenko, Theorem 0.0.2](https://web.ma.utexas.edu/users/juschenko/files/Lecture3.pdf#page=2)
motivates the [derived series argument](Mathematics/Extensions.md#which-groups-does-this-cover).
Amenability is local on finitely generated subgroups and passes both ways
across finite index. Every virtually solvable group is amenable.

### Growth and amenability

[Riley's argument for word balls](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=8)
is the starting point for our treatment of group actions.
[Why does slow growth give an invariant probability?](Mathematics/Amenability.md)
explains the proof for groups and actions. For a finite generating family, subexponential
growth of the balls about one point gives a Følner subsequence and an invariant finitely
additive probability on the acted-on set. Applying the argument to the group acting
on itself proves amenability of groups of subexponential word growth.

Use [`GGT.Amenability.SchreierBall`](GGT/Amenability/SchreierBall.lean) for the general
results. The [integer example](GGT/Amenability/Integers.lean) uses the
[unit-step count](GGT/Growth/Integers.lean) to obtain a translation-invariant probability.

[Löh, Proposition 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151)
motivates the [amenability criterion for HNN extensions](Mathematics/HNNAmenability.md).
The base must be amenable and at least one associated subgroup must equal the base.
For [Baumslag–Solitar groups](GGT/Examples/BaumslagSolitarAmenability.lean) the criterion
is `|m| = 1` or `|n| = 1`. In particular `BS(1,2)` is amenable with exponential growth.

The [proof of Lemma 4.2](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2011/2010_093.pdf#page=13)
motivates the [amalgam criterion](Mathematics/AmalgamAmenability.md). For proper
embeddings the edge group must be amenable and have index two in both factors.
These conditions suffice. A [free product of two nontrivial groups](GGT/BassSerre/ProductAmenability.lean)
is amenable exactly when both groups have order two.

### Local geodesics and powers

[Touikan, Theorem 3.8.4](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
motivates the [integer-time estimate](Mathematics/LocalGeodesics.md).
With product error δ and an integer r > 4δ, shortest subwalks up to length 2r
force distance at least half the elapsed time on every segment. This gives
[linear bounds on powers](GGT/Presentation/LocalPowers.lean) under a local
condition on repetitions. [Square loops](GGT/Examples/SquareLoops.lean)
explain the role of hyperbolicity.

### Finite subgroups in hyperbolic groups

[Meintrup and Schick, Corollary 8](https://arxiv.org/pdf/math/0209163#page=6)
gives [finiteness up to conjugacy](Mathematics/FiniteSubgroups.md). A single
ball contains a conjugate of every finite subgroup. This bounds subgroup
orders and the orders of torsion elements.
The small orbit in the [proof of Proposition 7](https://nyjm.albany.edu/j/2002/8-1.pdf#page=4)
suggests a [Rips face criterion](Mathematics/RipsFaces.md).
For a word metric with four-point error $2\delta$ and any scale at least
$4\delta+1$, the finite subgroups are exactly the setwise stabilisers of
faces under left translation.

### Shortening words in hyperbolic groups

[Löh, §6.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178)
and [Alonso et al., Theorem 2.16](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=27)
motivate [shortcuts and filling area](Mathematics/Dehn.md). Every finite generating
family of a word-hyperbolic group admits a [finite presentation](GGT/Presentation/Dehn.lean)
with a linear filling bound of constant one. [Dehn's algorithm](GGT/Presentation/Algorithm.lean)
decides triviality given a suitable finite table. The general theorem proves
existence of the table. [Free cancellation](GGT/FreeGroup/Dehn.lean) supplies
an explicit table for a free basis, with [executable checks](GGTTest/Presentation/Algorithm.lean).

### The square lattice and filling area

[Riley, Proposition 2.11 and Exercise 2.12](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7)
motivate [the exact Dehn function of the square lattice](Mathematics/PlaneFilling.md).
With coordinate generators and one commutator relation it equals
`⌊n/4⌋ · ⌊(n+2)/4⌋`. The [Heisenberg group](GGT/Examples/Heisenberg.lean)
gives the lower bound. [`Group.Presentation.dehnFunction`](GGT/Presentation/DehnFunction.lean)
works for any finite alphabet.

### Integral Heisenberg group

[Blachère, Theorem 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/87092)
and [Löh, §5.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
motivate [central length and growth](Mathematics/Heisenberg.md). With two
generators the largest central exponent in a ball equals the square lattice
Dehn function. The centre is distorted and growth has degree four for all
finite generating families. This excludes quasi-isometric embeddings into ℤ³.

### Restricted wreath products and the lamplighter group

[*Amenability 2*, Exercise 0.2](https://www.ias.edu/sites/default/files/math/wam/TNEx02.pdf#page=1)
motivates [the lamplighter example](Mathematics/Lamplighter.md). Two generators
give exponential growth in an amenable one-ended group. All torsion elements
square to the identity, yet finite subgroups have unbounded orders. The general
restricted wreath product is amenable exactly when both factors are.

[Cleary and Taback, Proposition 3.2 and Theorem 4.3](https://arxiv.org/pdf/math/0309344#page=5)
give [exact switch and move costs](Mathematics/Lamplighter.md#exact-word-length)
and dead ends of unbounded depth. With [−n,n] lit and cursor zero, length is
6n+1 and the first exit from the closed ball takes exactly 2n+1 steps.

[Lehnert, pp. 2–4](https://arxiv.org/pdf/math/0703636#page=2)
gives [uniform bounds on escape](Mathematics/Escape.md) for infinite
hyperbolic groups and groups with multiple ends. The lamplighter depths
therefore give independent proofs of one end and failure of hyperbolicity.

[Lehnert, Theorem 1](https://arxiv.org/pdf/math/0703636#page=4)
gives [finitely many dead ends](Mathematics/Escape.md#finitely-many-dead-ends-in-abelian-groups)
for any finite generators of an abelian group. With integer steps 2 and 3
they occur exactly at ±1, both with escape distance two.

### Integer lamps and the limits of finite window tests

[Mercier, Proposition 2.5 and Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=6)
separates travel and lamp costs. With integer lamps, move one step or adjust
the current lamp by one. For a stationary cursor, [one successful extension](Mathematics/LampWindows.md)
certifies conjugacy minimality. On the line, [the stable length](Mathematics/LampDrift.md)
of every cyclic geodesic equals the number of successful extensions by one
letter. The [verified calculator](GGT/Examples/LampCalculator.lean) computes
speed and tests cyclic geodesicity and shortest powers on arbitrary words.

[Brieussel and Gournay, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
motivate the travel bounds. [Two lamps](Mathematics/TwoLamps.md) give exact
examples with arbitrarily small speed relative to period length. With
[Button's shift and swap generators](https://arxiv.org/pdf/2603.06139#page=11)
in the cursor, [the first failure](Mathematics/DelayedShortcuts.md) occurs at
$L(L+4)/3+1$ letters for a family of periods of length $L=3n+2$.

[Brieussel and Zheng, §2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
provide diagonal products with separated switches. In the three-generator
cursor we compute [exact lengths of all powers of a pulse](GGT/Examples/PulseSpeed.lean).
Adding integer lamps gives a [four-generator example](Mathematics/NoWindowBound.md) that
has an executable word test but admits no computable window bound for detecting
whether every repetition is shortest.

[Elder and Rechnitzer, §2](https://arxiv.org/pdf/0907.3258#page=2)
distinguish different geodesic decisions. In the four-generator example the
[word test is computable](GGT/Examples/UndecidablePowers.lean), and one can
decide whether a word is shortest. Even on shortest inputs, no algorithm
decides whether all repetitions stay shortest. It is also undecidable
whether speed exceeds one. The same example rules out a
[computable coarse estimate](Mathematics/NoWindowBound.md#can-we-at-least-estimate-speed).
By contrast, a [finite automaton recognising all geodesics](GGT/Presentation/RegularPowers.lean)
gives a uniform bound on the number of repetitions to check.

### First Grigorchuk group

[Vorobets, §7](https://arxiv.org/pdf/1112.4574#page=25) describes the action on the
binary tree. Its vertices are finite words in `0` and `1`, with `0` on the left.
The generator `a` swaps the two subtrees at the root. The others fix the first level and
act recursively by `b = (a, c)`, `c = (a, d)` and `d = (1, b)`.
In `f * g`, the automorphism `g` acts first.

[Basic.lean](GGT/Vendor/Grigorchuk/Basic.lean) constructs `G`, proves it is infinite and
establishes relations including `(ad)⁴ = (ac)⁸ = (ab)¹⁶ = 1`. The first-level stabiliser
has index two. Its restriction homomorphism `psi` into `G × G` is surjective on each factor.

[Lysenok, Myasnikov and Ushakov, §2.2, Algorithm 2.4](https://arxiv.org/pdf/0808.2502#page=6)
describe recursive splitting. Our [word problem algorithm](Mathematics/WordProblem.md)
accepts an empty reduced word and rejects a single letter before recursing.
[WordProblem.lean](GGT/Grigorchuk/WordProblem.lean)
proves the following results.

- `mem_G_iff` characterises elements of `G` as evaluations of words in the four generators.
- `isTrivial_iff` proves the recursive identity test correct. After local reduction, a word
  of length at least two has strictly shorter section words. This ensures termination.
  `eval_eq_iff` reduces equality of two words to the identity test.
- `exists_sectionAt_mem_nucleus` gives each element a level at which all its sections lie
  in `{1, a, b, c, d}`. Closure under sections keeps them there at every deeper level.
  Minimality of this set remains to be formalised.

[*What is the Grigorchuk group?*, Theorem 7](https://math.osu.edu/sites/math.osu.edu/files/What_is_2019_Grigorchuk_Group.pdf#page=3)
and [Bartholdi, Proposition 4.2](https://arxiv.org/pdf/math/0012108#page=3)
give [a weighted proof of torsion](Mathematics/Grigorchuk.md).
`Grigorchuk.isPGroup` proves that this infinite finitely generated group
is a 2-group. Each element has order a power of two.

[Bartholdi, Propositions 4.2–4.3](https://arxiv.org/pdf/math/0012108#page=3)
lead to [subexponential growth and amenability](Mathematics/Grigorchuk.md#subexponential-growth-and-amenability).
`Grigorchuk.subexponential` works with any finite generating family.
`Grigorchuk.amenable` supplies an invariant probability on all subsets.

[Mann, Chapter 10](https://doi.org/10.1017/CBO9781139095129.011)
treats intermediate growth of this group. Our [lower bound](Mathematics/Grigorchuk.md#the-lower-bound-and-intermediate-growth)
comes from lifting pairs of words with bounded corrections.
`Grigorchuk.intermediate` proves that every ordinary word growth function
for a finite generating family eventually exceeds every polynomial and is
subexponential. The group has one end.

[Lysenok, Myasnikov and Ushakov, Lemma 2.2](https://arxiv.org/pdf/0808.2502#page=5)
leads to [detection on finite levels](Mathematics/Grigorchuk.md#how-deep-must-a-finite-test-look).
Level k+3 detects all nontrivial words of length at most 2^k. Its action
gives a finite 2-group quotient and an exponential upper bound on
[residual girth](Mathematics/Grigorchuk.md#finite-quotients-and-residual-girth).

[The level-three example](GGT/Grigorchuk/SchreierBall.lean) proves that `111` and `110`
are seven generator steps apart. The ball of radius `r` about `111` contains exactly
`min (r + 1) 8` points, strictly fewer than the corresponding word ball for every `r > 0`.

### The family G_ω

[Grigorchuk's 1984 paper](https://doi.org/10.1070/IM1985v025n02ABEH001281) introduced
this family. [Omega.lean](GGT/Grigorchuk/Omega.lean) defines it for sequences `ω : ℕ → Fin 3`.
Taking the right section of a generator indexed by `k` advances the offset in `ω`.
The three generators `b_ω`, `c_ω` and `d_ω` satisfy the Klein four relations. Different
indices can name the same element. For instance, the recursion for the constant zero sequence
gives `b_ω = 1` and `c_ω = d_ω`. The theorem `Gω_first` recovers `G` from the periodic
sequence `2, 1, 0, …`.

## Build and test

Lean and Mathlib are pinned to `v4.37.1`. With Lean installed through elan, run

```sh
lake exe cache get   # Download prebuilt Mathlib on first setup
lake build           # Build the library and check the regression tests
```

Use `import GGT` for the whole library. To build just the library, run `lake build GGT`.
Run `lake test` to check the [word-problem examples](GGTTest/Grigorchuk/WordProblem.lean)
and ball computations on [the binary tree](GGTTest/Grigorchuk/SchreierBall.lean),
[the integer line](GGTTest/Amenability/Integers.lean), [lattices](GGTTest/Growth/Lattice.lean),
[p4](GGTTest/Examples/WallpaperP4.lean), [free groups](GGTTest/FreeGroup/Growth.lean)
and [the periodic line](GGTTest/Examples/PeriodicLine.lean). The tests also check
the inclusion of the [even integers](GGTTest/Growth/EvenIntegers.lean) and the
[lower distance bound](GGTTest/Growth/QuasiIsometry.lean). Independent examples check
[boundaries](GGTTest/Tree/Expansion.lean), [hyperbolicity](GGTTest/Tree/Geometry.lean)
and the [obstruction from ends](GGTTest/Tree/Ends.lean). Further checks cover
[line automorphisms](GGTTest/Tree/Automorphism.lean) and
[free and amalgamated products](GGTTest/BassSerre/Products.lean).

## Provenance

[GGT/Vendor](GGT/Vendor) is a fixed snapshot of work by Ezequiel Souza dos Santos from
[mathlib4 PR #45522](https://github.com/leanprover-community/mathlib4/pull/45522)
at commit `9f99036a556c14a0ff1c53834fe94c552e31c62d`, used under
[Apache 2.0](LICENSE). It includes the [regular tree](GGT/Vendor/Tree/InfiniteRegularTree.lean)
and [binary tree](GGT/Vendor/Tree/InfiniteBinaryTree.lean) automorphisms and the construction
of the first Grigorchuk group. The port redirects local imports, collects two Mathlib lemmas
in [Supplement.lean](GGT/Vendor/Mathlib/Supplement.lean) and renames two projections
(`i.2` to `i.isLt` and `h.1` to `h.val`) for the style linter.

[ForwardChart](GGT/Manifold/ForwardChart.lean) and [InverseChart](GGT/Manifold/InverseChart.lean)
adapt Sébastien Gouëzel’s chart estimates from
[Mathlib’s Riemannian.Basic](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Manifold/Riemannian/Basic.lean).
[Computability.List](GGT/Computability/List.lean) adapts Mario Carneiro’s
[primitive recursive list results](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Computability/Primrec/List.lean)
to computable step functions. The source files retain the original credits.

The proofs cover the Lean implementations. The modules outside `GGT/Vendor` and the
regression tests are released by GXHI PTY LTD under the [Apache 2.0 licence](LICENSE).
