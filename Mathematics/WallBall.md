# How does a wall choice determine a direction outside balls?

**Sources.** Genevois, [Appendix A, proof of Proposition A.2](https://arxiv.org/pdf/1610.07791#page=54),
uses infinitely many walls separating a nonprincipal choice from a
basepoint. Krön, [proof of Theorem 5, case 1](https://arxiv.org/pdf/math/0010033#page=11),
uses nested components outside balls. We connect them directly.
For projection we use Fioravanti's
[proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30).

## A sector outside each ball

Let $D$ be a median graph with exact wall coordinates $W$.
Each [boundary choice](WallEnds.md) $b$ determines a
[ball direction](BallEnd.md) based at any vertex $o$.
Forgetting the infinite balls recovers its usual vertex end.

Indeed, $b$ differs from the row of $o$ on infinitely many labels.
Otherwise it would be a finite-change vertex of the [dual](WallDual.md),
and in a median graph all these vertices come from actual vertices of
$D$. Choose $n+1$ disagreements and request those sides. Every point
of the resulting sector is at distance at least $n+1$ from $o$.

The sector is nonempty by finite Helly and convex as an intersection
of sides. It therefore lies in one component outside the closed ball
of radius $n$. Any two sectors for the same choice meet, so the
component is independent of the finite list and the components are
nested. For a finite deletion use a ball containing it. The selected
component still contains a sector, which identifies the ordinary
vertex end. No enumeration of the labels is involved.

If the underlying vertex end is [undominated](Undominated.md),
there is a choice over it and there is only
[one ball direction](BallEscape.md) above it. Thus that direction
is attained. In general [the image](Visible.md) can be smaller.

## Two tests for projections

A [gate](Gates.md) $p$ to a set in a connected graph fixes a ball
direction if and only if for each target radius $m$ some entire
selected component maps outside the ball of radius $m$ about $o$.

Necessity follows from the definition. For sufficiency ask for
images farther than $m+d(p(o),o)$ and pass to a smaller selected
component outside radius $m$. Every point $y$ on a shortest path
from $x$ to $p(x)$ has the same gate as $x$. If $y$ were in the
radius-$m$ ball, nonexpansion would give
$d(p(x),p(o))=d(p(y),p(o))\le m$, contradicting our choice.
The path therefore stays in the selected component.

For a median graph, project to a nonempty convex vertex set. The
[projected row](GateEnd.md) of $b$ may itself be nonprincipal.
Whenever it is, it determines the same ball
direction as $b$. To see this, choose a sector in the projected
direction beyond the larger radius above. Vertices agreeing with
$b$ on those labels have gates in that sector. The same path argument
puts those vertices in the projected component outside radius $m$.

For example, northeast projects to east on the horizontal axis of
the square grid. They are distinct choices giving the same ball
direction. A claim about one projected row only controls a sector.
The test on the gate itself requires an entire component.

## Lean results

* [WallBall](../GGT/Ends/WallBall.lean) proves `infinite_diff`,
  `sector_outside`, `toEnd_toBallEnd` and `exists_toBallEnd` in
  `SimpleGraph.WallDual.Boundary`. Use `toBallEnd` for the map.
* [BallGate](../GGT/Ends/BallGate.lean) proves
  `SimpleGraph.IsGate.mapsBallEnd_iff` and `Boundary.toBallEnd_gateRow`.
  The [tests](../GGTTest/Ends/WallBall.lean) apply these to products.
