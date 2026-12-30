# How many rounds of medians suffice?

**Sources.** Chen, Poulin, Tao and Tserunyan,
[Corollary 2.21](https://arxiv.org/pdf/2308.13010v2#page=11),
give finite Helly for convex sets in median graphs. We adapt the
three-way recursion from Balder ten Cate's
[proof of Proposition 3.1, p. 9](https://arxiv.org/pdf/2609.08961#page=9).
His setting is interpolation over a finite algebra. Here the inputs are
already available for pairs of requests, and each request is a convex
set in a possibly infinite graph. We determine the exact worst case
for the number of rounds.

## Starting with pairs

In a [median graph](Medians.md) take a nonempty set $S$ of starting
vertices. Let each request be membership in an interval-convex set.
Suppose every two requests, including a request twice, have a common
witness in $S$.

Round zero is $S$. At each successive round take all medians of triples
from the previous round. We may use the same input three times, so every
vertex remains available. The largest number of requests we can always
satisfy simultaneously by round $k$ is $m_k$, where

$$
m_0=2,\qquad m_{k+1}=m_k+\lfloor m_k/2\rfloor.
$$

The first values are $2,3,4,6,9,13,19,28$. For example, five requests
can require three rounds. This measures the depth of the calculation.
It leaves open the best total number of median operations.

## Why three smaller lists suffice

Suppose the current guarantee is $m$ and the new list $F$ has $n$
distinct requests with $m<n\le m+\lfloor m/2\rfloor$. Put $r=n-m$.
Choose disjoint parts $P,Q$ of $F$ of size $r$ each. Give the three
inputs the following lists.

$$
F\setminus P,\qquad F\setminus Q,\qquad P\cup Q.
$$

Each list has size at most $m$ since $2r\le m$. Every request occurs
in two lists. The median lies between the two corresponding inputs,
so convexity guarantees it satisfies the request. If $n\le m$ we can
repeat the same witness. This argument counts rounds from the given
pair witnesses. It does not implement the search for them.

## Why the guarantee stops there

Use [Ovchinnikov's cube, §2, pp. 2–3](https://arxiv.org/pdf/0704.0010#page=2).
Vertices are finite subsets of a set of labels. Each edge toggles one
label. Distance counts the labels in the symmetric difference, since
one can toggle just those labels and every one must change. The median
retains labels present in at least two inputs.

Start with all subsets of size at most two. Request the presence of
individual labels. Every pair is witnessed. If $M$ is the median of
$X,Y,Z$, each label in $M$ consumes at least two occurrences, hence

$$
2|M|\le |X|+|Y|+|Z|.
$$

Induction bounds the size in round $k$ by $m_k$. Conversely, the
three lists above have median exactly $F$, since they never use labels
outside $F$. Thus **round $k$ consists of all subsets of size at most
$m_k$**. With infinitely many labels, $m_k+1$ distinct positive
requests defeat the bound at every $k$ in the same graph.

The [four-coordinate example](MedianClosure.md) is the case of four
positive requests in a binary cube inside the integer grid. With
infinitely many labels we can instead ask which
[boundary choices](CubeEnd.md) can be approached.

## Lean results

* [MedianDepth](../GGT/Metric/MedianDepth.lean) defines
  `medianRound` and `medianCapacity` in `SimpleGraph`.
  `median_cover` constructs the three lists and
  `IsMedianGraph.medianRound_helly` gives the bound.
* [FiniteSupportCube](../GGT/Metric/FiniteSupportCube.lean) proves
  `distance`, `walls`, `median_iff`, `weight` and `round_iff` in
  `FiniteSupportCube`. The
  [checks](../GGTTest/Ends/SectorDepth.lean) evaluate the first eight
  capacities and prove that five positive requests first succeed in
  round three.
