# Which wall projections survive in the Gromov boundary?

**Sources.** Fioravanti, [Theorem 4.14(3)](https://arxiv.org/pdf/1708.01005#page=29)
and [proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
describes projection to the closure of a closed convex set in a
complete locally convex median space with compact intervals. Oyakawa,
[Lemma 5.3](https://arxiv.org/pdf/2509.04613v2#page=21),
identifies the fibres by finite difference for hyperbolic CAT(0)
cube complexes. Here we
compare the image of a choice with the existence of a sequence
inside the set.

## A test for arbitrary subsets

Take a median graph with exact [wall coordinates](Walls.md).
A Gromov class has a representative in a subset $S$ if and only
if some [wall choice mapping to it](WallClass.md) is adherent to
$S$. This means that every finite list of requirements from that
choice can be met in $S$. No convexity or hyperbolicity is needed.

Take an ultrafilter containing every tail. The limit of a
representative in $S$ along this ultrafilter is a
nonprincipal choice in the same class. It meets the finite test
by construction. Conversely, use adherence to construct a sample
in $S$. Choose finite lists $F_k$ of more than $k$ disagreements
with the basepoint and meet the first $n+1$ lists at stage $n$.

## The gate test

Now take $S$ nonempty and convex. The [gate rule](GateEnd.md)
retains each side meeting $S$ and reverses the other choices.
If the result is nonprincipal it has the same ambient Gromov
class as the original choice. To see this, take $p\in S$.
Every label separating $p$ from the result also separates $p$
from the original choice. Infinitely many such labels remain
after moving to any other basepoint. These shared labels suffice
for equality of classes.

With uniformly thin triangles the result is nonprincipal **exactly
when the class has a representative in** $S$. A surviving choice
is adherent to $S$ by finite realisation of projected coordinates.
Conversely, an adherent choice in that class differs from the
original on only [finitely many labels](WallFibre.md). The gate
fixes the adherent choice. It acts separately on each label, so
the two outputs also differ only finitely. A nonprincipal choice
differs from every vertex on infinitely many labels.

Consequently, in this setting the wall test agrees with the
[unboundedness test for projected sequences](GateSequence.md).
An individual choice can change while its class stays fixed.

## The grid without thin triangles

The north and east choices have equal Gromov classes through the
northeast choice. Yet the horizontal projection sends north to
the origin and fixes east. Thus survival need not be a property
of the whole class without the extra hypothesis.

## Lean results

[GateClass](../GGT/Ends/GateClass.lean) proves
`SimpleGraph.WallDual.Boundary.represented_iff_adherent`,
`toGromov_gateRow` and `gateRow_notMem_iff_represented`.
The [tests](../GGTTest/Ends/GateClassTest.lean) combine the
[grid projections](GateEnd.md) with the wall and sequence tests.
