# How far does a locally shortest walk get?

[Touikan, Theorem 3.8.4 and Figure 3.8.5](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
give a local-to-global theorem for geodesic spaces and a square grid example.
Our version uses integer times and the [Gromov product bound](Hyperbolicity.md)
on vertices. We derive the constants directly.

## A test on short segments

Let $f(0),\ldots,f(n)$ be a walk in a connected graph with product error
$\delta$. Choose an integer $r>4\delta$. Suppose every subwalk of length at
most $2r$ realises the distance between its endpoints. Then for $i\le j\le n$,

$$
j-i\le 2d(f(i),f(j)).
$$

In particular the walk is a [quasi-geodesic](Morse.md) with constant two.
The [formal statement](../GGT/Metric/LocalGeodesic.lean)
`SimpleGraph.Connected.local_geodesic_bound` works with vertex sequences.
The window already forces adjacent vertices at consecutive times. In a tree
one can take $r=1$, so the test rules out immediate reversals.

## Why the estimate persists

Fix the starting vertex $o=f(i)$. For a segment longer than $2r$, call its
last vertex $z$ and the vertices $r$ and $2r$ steps before it $y$ and $x$.
The distance from $x$ to $z$ is $2r$. The four-point inequality gives

$$
d(o,y)+2r \le \max\{d(o,x)+r, d(o,z)+r\}+2\delta.
$$

Inductively $d(o,y)\ge d(o,x)+r/2$. The first term in the maximum is too
small. The second gives $d(o,z)\ge d(o,y)+r-2\delta$, gaining at least
$r/2$ again. For segments of length at most $2r$, the distance is the
length, which starts both the progress estimate and the claimed bound.

## Repeating a word

Suppose a nonempty signed word $w$ of length $L$ represents $g$ in a group
with this product bound for the chosen word metric. Require every block of
length at most $2r$ in **every** repetition to be geodesic, including blocks
that cross a join. Applying the bound to prefix products gives

$$
mL\le 2\ell(g^m),\qquad \ell(g^m)\le mL
$$

for every natural $m$. Thus $g$ has infinite order. The
[power theorems](../GGT/Presentation/LocalPowers.lean) assume the block condition.
They do not implement a decision procedure. Checking one copy would miss the
cancellation between copies of a reduced free word such as $aba^{-1}$.

## Why hyperbolicity matters

In the axial integer grid, walk round a square of side $s\ge 1$. Every segment
of at most $s$ steps has no coordinate reversal. Its length is the sum of
the absolute coordinate differences. Yet the entire walk returns to its
starting point after $4s$ steps. Increasing $s$ defeats any fixed window
and quasi-geodesic constant. The [square construction](../GGT/Examples/SquareLoops.lean)
and [importing examples](../GGTTest/Tree/LocalGeodesic.lean) check this
obstruction, the tree test and the consequence for finite-order elements.
The same [axial grid has unique medians](Medians.md#start-with-a-tree-and-a-grid)
for all vertex triples, so this property also permits arbitrarily long square loops.
