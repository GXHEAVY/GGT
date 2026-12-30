# Different neighbours on the same lattice

[Baake and Grimm, Figure 1 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=4)
draw the A₂ and G₂ steps and list their coordination sequences. A step joins
a lattice site to its translate by **any** root. Our coordinates are relative
to short roots at 120 degrees.

## Choose the steps

In the A₂ graph we allow $(1,0),(0,1),(1,1)$ and their negatives. For G₂
add $(-1,1),(2,1),(1,2)$ and their negatives. Both lists contain a basis
of the translation lattice. Thus the vertices agree, while the degrees
are six and twelve respectively. For example, $(2,1)$ is one step from
the origin in G₂ and two steps away in A₂.

To check the coordinates, let $α,β$ be the short and long simple roots
of G₂. Our two basis vectors are $α$ and $α+β$. A pair of simple root
coefficients $(a,b)$ becomes $(a-b,b)$, an invertible integer change
of basis. [The coefficient check](../GGT/Crystallography/G2Coordinates.lean)
compares all twelve entries to [Mathlib's list](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/RootSystem/Finite/G2.lean#L307-L316).
This checks the step vectors. We do not construct a root pairing or identify
a Coxeter group with the lattice.

## Measure distance

The [translation graphs](../GGT/Crystallography/RootGraphs.lean) are Cayley
graphs. Thus the distance from $u$ to $v$ is the word length of $v-u$.
The letters here are translations by roots. [Coxeter length](CoxeterLength.md)
counts simple reflections.

In A₂ the [length](../GGT/Crystallography/Hexagon.lean) of $(x,y)$ is

$$
\max\{|x|,|y|,|x-y|\}.
$$

This is the [hexagonal grid distance](https://www.redblobgames.com/grids/hexagons/#distances)
in cube coordinates $(x,-y,y-x)$. One step changes each coordinate by at
most one. Conversely, when both $x$ and $y$ are positive, subtract $(1,1)$
until one is zero. For two negative coordinates add $(1,1)$ instead. Finish
with axial steps. For opposite signs, axial steps already achieve $|x-y|$.

## Count sites

At positive radius $n$ the boundary of the three strips is a hexagon.
Follow the vertices

$$
(n,0),\ (n,n),\ (0,n),\ (-n,0),\ (-n,-n),\ (0,-n)
$$

in order and return to the start. Each side contributes its initial point
and excludes its final point. The [boundary bijection](../GGT/Crystallography/HexagonSides.lean)
gives $6n$ distinct points. At radius zero we have only the origin.

The [sphere enumerator](../GGT/Growth/WordSphereFinset.lean) takes differences
of successive [Schreier balls](SchreierBalls.md). The [executable tests](../GGTTest/Crystallography/RootGraphs.lean)
compare the first five positive shells to the published counts.

| Graph | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A₂ | 1 | 6 | 12 | 18 | 24 | 30 |
| G₂ | 1 | 12 | 30 | 48 | 66 | 84 |

[Baake and Grimm, p. 5](https://arxiv.org/pdf/cond-mat/9706122#page=5)
give the G₂ count. The [three-layer calculation](G2Shell.md) proves
$18n-6$ at every positive radius.
