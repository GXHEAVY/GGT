# Which branching trees have Cantor end space?

**Sources.** [Druţu and Kapovich, Exercise 9.21, pp. 294–295](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314)
ask for the Cantor conclusion when all but finitely many vertices
have the same degree at least three. [Mosher, Sageev and Whyte, §3.1, p. 129](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n1-p02.pdf#page=15)
give it for bounded-valence bushy trees. Their [§2.1, p. 118](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n1-p02.pdf#page=4)
requires a uniform bound on the distance to a vertex whose deletion
leaves at least three unbounded components.

**An infinite locally finite tree in which all but finitely many
vertices have degree at least three has end space homeomorphic to
the space of infinite binary sequences.** Degrees can vary, even
without a common upper bound. No group action is required. We work
with [ends](Ends.md) defined by finite vertex cuts. The comparison
with compact cuts in a geometric realisation is a separate question.

## Why every neighbourhood branches

Fix an end and a finite cut that specifies a [basic neighbourhood](EndTopology.md)
of it. Enclose the cut and all the exceptional vertices in a finite
closed ball. In the component chosen by the end outside that ball,
pick a vertex $x$. Each vertex outside the ball has at least two
neighbours farther from the centre. In a [tree](Trees.md) only the
neighbour towards the centre can fail this test.

Now delete $x$ as well. Each remaining component is infinite.
Otherwise take a vertex farthest from the centre in a finite component.
At most one of its two outward neighbours was $x$, so the other
still belongs to that component, contradicting maximality.

Two outward neighbours of $x$ lie in different components after
the deletion because the unique path between them passes through
$x$. Each of these infinite components carries an end. Both ends
agree with the original choice outside the ball, hence also at the
prescribed cut. At least one differs from the original end.
This gives perfectness. Infinitude and local finiteness supply an
end, so the [Cantor criterion](CantorEnds.md) applies.

## Where the hypotheses matter

* A rooted binary tree has degree two at its root and three elsewhere.
  With unit edges the closed ball of radius zero is the root alone.
  Deleting it leaves two components. The count $2^i$ in the exercise
  hint fits deleting the vertices of depth strictly less than $i$.
  Deleting the closed ball of integer radius $i$ leaves one branch
  for each of the $2^{i+1}$ vertices at depth $i+1$.
* A one-vertex tree satisfies the degree condition by making its
  vertex exceptional. Its end space is empty. This is why we require
  an infinite tree.
* The integer line has degree two everywhere and just [two ends](TwoEnds.md).

## Lean declarations

In [Tree.Cantor](../GGT/Tree/Cantor.lean) use
`open scoped SimpleGraph.EndTopology`.

* `ComponentCompl.infinite_of_two_higher` works in any graph with
  two distinct neighbours of strictly greater natural-number height
  outside the original cut at each remaining vertex.
* `IsTree.eq_of_adj_mem_component` separates the neighbours of
  a deleted vertex. For a single deletion,
  `IsTree.card_componentCompl_singleton` counts all components
  by the degree in the locally finite case.
* `IsTree.perfect_ends_of_cofinite_degree` allows an empty end space.
  `IsTree.cantor_ends_of_cofinite_degree` assumes infinitude as well.

The [Lean tests](../GGTTest/Tree/Cantor.lean) specialise the result to
eventually constant degree and to the binary degree pattern, including
the root count. They also check the singleton and the line. The count
at general depth is explanatory.
