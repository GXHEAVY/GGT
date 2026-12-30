# Which directions contain a geodesic ray?

**Source.** Genevois, [Appendix A, pp. 53–55](https://arxiv.org/pdf/1610.07791#page=53),
assumes countably many hyperplanes and constructs a ray for each
prescribed Roller choice in the proof of Proposition A.2. We seek a
ray in the same components outside balls. This permits an arbitrary
set of labels.

## The image of the wall boundary

Take a median graph with exact wall coordinates. Fix a basepoint
$o$ and a [ball direction](BallEnd.md), with component $C_n$
outside each closed ball of radius $n$. The following are equivalent.

1. The direction comes from some [nonprincipal wall choice](WallBall.md).
2. There is a sequence $r$ starting at $o$ with successive vertices
   adjacent and $d(o,r(m))=m$, eventually in $C_n$ for each $n$.

The distance condition makes every segment shortest. A shortcut
would shorten the path from the basepoint. The
[clique chain](CliqueChain.md) gives a ball direction satisfying
neither condition. Both hold above each undominated vertex end.

## From a choice to a ray

Keep the following condition at the current vertex $x$. For some
finite sector of the choice, every point $y$ of the sector admits a
shortest path from $o$ through $x$. This holds at $o$.

Shrink the sector by adding a test excluding $x$. It stays nonempty
and convex. Take the first step from $x$ towards its gate in the
smaller sector. For each destination $y$ in that sector, the distance
from $o$ to $y$ is the sum of the distances from $o$ to $x$, from
$x$ to the gate, and from the gate to $y$. The step therefore
increases distance from $o$ by one and preserves the condition.
Repeat.

After $m>n$ steps, choose a destination in both the current sector
and a sector selecting $C_n$. A shortest continuation from $r(m)$
to this destination stays outside radius $n$ since distance from
$o$ keeps increasing. Thus $r(m)$ belongs to $C_n$.

## From a ray to a choice

On a geodesic ray each label changes at most once. Otherwise a
segment would change a label twice and would be longer than its
endpoints' wall distance. Choose the eventual side of each label.
Every finite list holds simultaneously far enough along the ray.

If a vertex $x$ realised this choice, every $r(m)$ would lie between
$o$ and $x$. Indeed, a label separating $o$ from $r(m)$ must keep
its new value. Taking $m>d(o,x)$ gives a contradiction. The choice
is therefore nonprincipal. Each sector selecting a component outside
a ball contains a tail of the ray, so its ball direction is the
given one.

## The distinction matters

In the [finite-subset cube](CubeEnd.md) on an uncountable set, the
all-positive choice is consistent. A sequence of finite subsets can
visit only countably many labels, so no ray makes every prescribed
choice eventually. The theorem gives a ray in the same ball direction.
The uncountable example is illustrative.

[Visible](../GGT/Ends/Visible.lean) defines `SimpleGraph.BallEnd.Visible`
and proves `visible` and `exists_iff_visible` in
`SimpleGraph.WallDual.Boundary`. The [tests](../GGTTest/Ends/WallBall.lean)
use the criterion to exclude a geodesic representative.
