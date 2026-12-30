# Can one starting point test every median?

**Sources.** [Dos Santos, Hohlweg and Trufanov, §3.1, equation (2) and
Proposition 3.11](https://arxiv.org/pdf/2604.18822#page=9) use left
translation of weak order and medians with the identity.
[Dixon, Examples 1 and 2, pp. 387 and 391](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5005F1930F6877DE28A58FD9B4A262CC/S0004972700034055a.pdf/groups_with_a_cayley_graph_isomorphic_to_a_hypercube.pdf#page=3)
gives two displays to compare for the dihedral group of order eight.
[Imrich, Klavžar and Mulder, Theorem 2.2](https://faculty.washington.edu/moishe/branko/MR/Maximal%20simplicial%20arrangements/Simplicial%20Arrangements/Imrich.Klavzar.pdf#page=3)
provides the seven-vertex example when applied to a triangle.

Suppose a connected graph has [wall coordinates](Walls.md) $W$ recording
distances exactly. Orient them so that $W(o)=\varnothing$ at a chosen
vertex $o$. Suppose also that an automorphism can carry $o$ to any vertex.
Then the graph is median **if and only if every intersection of two
coordinate sets occurs as a coordinate set**.

Indeed the [majority](Medians.md#what-can-the-walls-tell-us) of $W(x)$,
$W(y)$ and the empty set is $W(x)\cap W(y)$. Thus intersection tests
precisely the triples containing $o$. For an arbitrary triple, bring its
third vertex to $o$, solve there and transport the answer back. This
uses preservation of distance by automorphisms. They need no specified
action on the labels.

Left multiplication supplies these automorphisms in a Cayley graph
with steps on the right. This works for arbitrary groups. The
[right-angled Coxeter calculation](CoxeterMedians.md) has the extra
benefit of identifying the labels with reflections.

## What can be checked on a finite table?

[`interTest`](../GGT/Metric/RootedMedian.lean) takes one finite set of
labels per vertex. For each ordered pair of rows, it asks whether their
intersection occurs in the table. With $n$ vertices this requires at
most $n^2$ pair checks with at most $n$ candidate rows per pair. This
counts comparisons, leaving the cost of operations on sets separate.

The Boolean function only checks intersections. Even a constant empty
table passes. The theorem `interTest_cayley` requires connectivity,
exact wall distances and the empty identity row. In the examples
`walls_of_layers` certifies the first two by checking the neighbour
lists and [breadth-first layers](../GGT/Graph/BreadthFirst.lean).
Each ordered pair has to occur at exactly the layer predicted by the
number of changed bits.

| Graph | Possible ordered pairs | Intersection test | Median graph |
| --- | ---: | --- | --- |
| Order-six dihedral group, two reflections | 36 | Fails | No |
| Order-eight dihedral group, three reflections | 64 | Passes | Yes |
| Three-cube missing the top corner | 49 | Passes | No |

The [tests](../GGTTest/Metric/RootedMedian.lean) execute all three
Boolean checks. The [six-cycle and punctured cube](../GGT/Examples/RootedLimits.lean)
explain the two negative answers. In the six-cycle, rows `110` and
`011` would require `010`, which is missing. In the punctured cube
all proper subsets of three labels occur. They are closed under
intersection, yet `110`, `101` and `011` need the missing majority
`111`. The transitivity hypothesis fails here.

## Which generators give the cube?

In the [dihedral example](../GGT/Examples/DihedralCube.lean) write
$r$ for a quarter turn and $s$ for a reflection. Take $a=r^2$, $b=s$
and $c=sr$. They satisfy the relations in Dixon's Example 1(iii),
including $bc=cba$. That display lists the generators $a,b,c$.
With those steps, $bcbca=1$ gives a closed walk of length five.
Such a walk is impossible in a median graph. On each edge, distances
from the identity change by one, as the median of the two endpoints
and the identity must be an endpoint.

[Dixon's Example 2, p. 391](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5005F1930F6877DE28A58FD9B4A262CC/S0004972700034055a.pdf/groups_with_a_cayley_graph_isomorphic_to_a_hypercube.pdf#page=7)
lists $T_3=\{z_2z_3,z_3,wz_1\}$. Writing $a=z_2$, $b=z_3$ and $c=wz_1$
in that calculation gives **$ab,b,c$**. Dixon's relation
$z_3^{-1}wz_3=wz_2$ gives $bcb=ca$, hence $bc=cba$ since $a$ commutes
with $b$. This change of letters is a paper calculation. Lean checks
the relations directly in the dihedral group. The new steps are three reflections.
Now all eight three-bit rows occur and graph distance counts bit changes.
This gives the cube, even though $b$ and $c$ do not commute. The
distinction concerns the displayed generators in the first example.
The group is the same in both calculations.

```lean
import GGT.Examples.DihedralCube

open SimpleGraph DihedralCube

example : ¬ printed.IsMedianGraph ∧ (mulCayley reflections).IsMedianGraph :=
  ⟨printed_not_median, median⟩
```

These small checks leave the problem of constructing suitable coordinates
from an arbitrary presentation open here.
