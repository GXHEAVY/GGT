# How does a quasi-isometry act on the Gromov boundary?

**Source.** Gouëzel, [§16, pp. 105–109](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105),
proves product estimates, compatibility with composition and a
boundary homeomorphism for geodesic Gromov-hyperbolic spaces in Isabelle. We compare vertex sequences
and their components outside balls. Our conclusions are set-theoretic.

## A comparison of two maps

Let $f:D\to E$ be a [quasi-isometric embedding](QuasiIsometry.md)
between connected graphs. Suppose $E$ has uniformly
[thin triangles](Hyperbolicity.md). The same then holds in $D$.
Choose basepoints $o$ in $D$ and $p$ in $E$ independently.

Applying $f$ term by term induces an injection on
[Gromov boundary classes](ProductBoundary.md). Composing embeddings
with hyperbolic targets composes the induced maps. A uniformly
bounded change of an embedding leaves its map unchanged.
A quasi-isometry gives a bijection.

There are two ways to obtain a [ball direction](BallEnd.md) in
$E$ from a boundary class in $D$. One can first apply $f$ on
the boundary and then take the direction of the image sequence.
Or one can first take the direction in $D$ and transport its
nested components by $f$. The results agree. Indeed the preimage
direction has a component sufficiently far out whose whole image
lies in a given component of the transported direction. The
representative sequence eventually lies in that source component,
so its image has the required tail. This comparison needs neither
local finiteness nor medians.

## Why the product test survives

If $(x|y)_o>k$, every shortest path from $x$ to $y$ stays outside
the closed ball of radius $k$. In the opposite direction, suppose
$(x|y)_o\le k$ for a natural number $k$, with triangles $C$-thin.
Every such path has a vertex within $k+2C$ of $o$.

To see this, take either endpoint if it is within $k$. Otherwise
mark $z$ at distance $d(o,x)-k$ from $x$. This leaves at least
$d(o,y)-k$ steps before $y$. Thinness gives a vertex $t$ within
$C$ of $z$ on a chosen shortest path from $x$ or $y$ to $o$.
From the corresponding endpoint to $t$ the distance is at least
the distance to $o$ minus $k+C$. Hence $d(o,t)\le k+C$.

By [finite Morse stability](Morse.md), a shortest path in $D$
mapped by $f$ and a shortest path between the images stay uniformly
close in both directions. A bounded product on either side therefore
forces a bounded product on the other, allowing the fixed offset
$d(f(o),p)$. This proves equivalence of the two joint divergence
tests. In the target, equality of classes implies the direct test,
giving injectivity. For a quasi-isometry use a coarse inverse.
Each composite moves points a uniformly bounded distance.

## Example and scope

Projection of the [line times an infinite star](StarBall.md) to
the line induces a bijection on boundary classes compatible with
the map on ball directions. The product has only one finite-cut
end. The argument makes no assertion of a bijection on finite-cut
ends or of a topology on the boundary.

## Lean results

* [ProductMap](../GGT/Ends/ProductMap.lean) proves
  `SimpleGraph.Connected.high_product`, `near_of_low_product`
  and `sharesProducts_iff_of_embedding`.
* [BoundaryMap](../GGT/Ends/BoundaryMap.lean) defines
  `SimpleGraph.GromovBoundary.map` and proves `map_injective`,
  `map_eq_of_close`, `map_comp`, `map_bijective`, `mapsBallEnd`
  and `naturality`. The [tests](../GGTTest/Ends/BoundaryTest.lean)
  apply the bijection and direction comparison to the projection.
