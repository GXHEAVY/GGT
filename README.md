# GGT · Geometric group theory in Lean

**This is an early work in progress by GXHI LABS.**

GGT is a Lean 4 library of established results in geometric group theory and neighbouring
fields. The mathematical expositions explain the arguments and link to the formal proofs.
You can read them without installing Lean. To check the proofs or use them in your own
work, see [Build and test](#build-and-test).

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

### The wallpaper group p4

[Huang, §2.6, Case 2.6.1](https://digicoll.lib.berkeley.edu/record/313094/files/2025Spring_Huang_Siqi.pdf#page=34)
describes the square lattice with quarter-turns. [Seven symmetries, five lattice
points](Mathematics/WallpaperP4.md) explains the difference between counting group
elements and counting images of the origin. [`GGT.Examples.WallpaperP4`](GGT/Examples/WallpaperP4.lean)
proves the translation subgroup has index four and both counts grow quadratically.

### Quasi-isometries and rank

[Löh, Proposition 5.2.4 and Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
relate [growth comparison and lattice rank](Mathematics/QuasiIsometry.md).
For groups with finite-index lattices of ranks `d` and `e`, a quasi-isometric
embedding from the first to the second exists exactly when `d ≤ e`. A quasi-isometry
exists exactly when `d = e`. This includes arbitrary finite generating families.

Use [`GGT.Metric.QuasiIsometry`](GGT/Metric/QuasiIsometry.lean) for metric spaces,
[`GGT.Growth.QuasiIsometry`](GGT/Growth/QuasiIsometry.lean) for word growth and
[`GGT.Growth.LatticeMetric`](GGT/Growth/LatticeMetric.lean) for the classification.
The [lattice examples](GGT/Examples/LatticeComparison.lean) distinguish ℤ² from
ℤ³ and compare them with p4.

### Graph distances and periodic graphs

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
gives `k = 2`.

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

[Woess, §21.A](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=246)
motivates the [trichotomy for ends](Mathematics/Ends.md#how-many-ends-can-there-be).
Infinite connected locally finite graphs with finitely many vertex orbits have
[one, two or uncountably many ends](GGT/Ends/Hopf.lean). This includes Cayley
graphs of infinite groups with a finite generating family.

[Lyons and Peres, Exercise 7.3 and Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf)
motivate [counting disjoint cuts](Mathematics/EndExpansion.md). Under the same
graph hypotheses, three distinct ends imply [positive vertex expansion](GGT/Ends/Expansion.lean).
This applies to every finite generating family of a group with infinitely many ends.

[Behrstock, Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=9)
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

### Finite subgroups in hyperbolic groups

[Meintrup and Schick, Corollary 8](https://arxiv.org/pdf/math/0209163#page=6)
gives [finiteness up to conjugacy](Mathematics/FiniteSubgroups.md). A single
ball contains a conjugate of every finite subgroup. This bounds subgroup
orders and the orders of torsion elements.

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

### First Grigorchuk group

[Vorobets, §7](https://arxiv.org/pdf/1112.4574#page=25) describes the action on the
binary tree. Its vertices are finite words in `0` and `1`, with `0` on the left.
The generator `a` swaps the two subtrees at the root. The others fix the first level and
act recursively by `b = (a, c)`, `c = (a, d)` and `d = (1, b)`.
In `f * g`, the automorphism `g` acts first.

[Basic.lean](GGT/Vendor/Grigorchuk/Basic.lean) constructs `G`, proves it is infinite and
establishes relations including `(ad)⁴ = (ac)⁸ = (ab)¹⁶ = 1`. The first-level stabiliser
has index two. Its restriction homomorphism `psi` into `G × G` is surjective on each factor.

[Lysenok, Myasnikov and Ushakov, §2.2](https://doi.org/10.4171/GGD/108) describe the
recursive splitting method. [WordProblem.lean](GGT/Grigorchuk/WordProblem.lean)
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
motivates the [lower bound and intermediate growth](Mathematics/Grigorchuk.md#the-lower-bound-and-intermediate-growth).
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

The proofs cover the Lean implementations. The modules outside `GGT/Vendor` and the
regression tests are released by GXHI PTY LTD under the [Apache 2.0 licence](LICENSE).
