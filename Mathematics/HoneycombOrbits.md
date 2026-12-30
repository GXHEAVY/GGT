# How far does the honeycomb dual reach?

**Sources.** Eppstein, [§2, Figure 1 and pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2),
describes the two layers. Nica,
[Proposition 4.9](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10)
and [Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
gives generation by medians and the cubic grid description of the
honeycomb dual. We work out the distances and show how to obtain each
point by taking just one median of three nearest sites.

## From two orbits to infinitely many

In the [completed graph](HoneycombDual.md), write $h(x)$ for the sum of
the three coordinates of a grid point $x$. A translation of the original
cell addresses by $(a,b)$ adds $(-a,-b,a+b)$ to each grid point. This
preserves height. Conversely, if $x$ and $y$ have equal height, choose
$a=x_1-y_1$ and $b=x_2-y_2$. The first two coordinates now match, and
the common sum forces the third.

Thus **each integer height is one translation orbit**. Every step
changes height by one. Fix any point at height $r$. Its minimum distance to the orbit
of height $s$ is $|r-s|$, achieved by adjusting one coordinate. The
original sites occupy just heights 0 and 1. Their distance from $x$,
measured to the nearest site, is therefore

$$
d=\min\{|h(x)|,|h(x)-1|\}.
$$

For instance $(0,0,-2)$ is two steps away. By replacing $-2$ by $-n$
we get every depth $n$. Compare the [even translations of the line](PeriodicGraphs.md),
where the orbit of zero comes within one step of every integer.

The inclusion preserves distances exactly. It fails the coarse density
test of [Löh, Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97)
for a [quasi-isometry](QuasiIsometry.md). This calculation concerns
the specified inclusion and the full cell translation group. It does
not decide the existence of other quasi-isometries.

## Three nearest points suffice

The distance formula works for any finite set of at least one
coordinate. Now assume there are at least three. To reach a nearest
point, add $-h(x)$ if $h(x)\le 0$, or $1-h(x)$ otherwise, to just one
coordinate. This moves exactly $d$ steps. Make three copies, correcting
a different coordinate in each. In any given coordinate at least two
copies still have the original value. Hence $x$ is their
[median](Medians.md). This works at depth zero as well, when the three
copies coincide.

At $(0,0,-2)$ the nearest points so obtained are
$(2,0,-2)$, $(0,2,-2)$ and $(0,0,0)$. Their corresponding $A$ sites
have addresses $(-2,0)$, $(0,-2)$ and $(0,0)$. Each pair is four steps
apart.

More generally each pair is **exactly $2d$ apart**. This is optimal
for each pair separately. If three sites have median $x$, the interval
between any two contains $x$. Their distance is the sum of their two
distances to $x$, each at least $d$. The construction attains all
three bounds simultaneously.

With at least two coordinates, corrections along two distinct axes
give two different nearest points at any positive depth. Consequently there can be no
[gate](Gates.md) from such a point to the layers.

## Lean results

* [DiamondHeight](../GGT/Metric/DiamondHeight.lean) proves
  `IntegerGrid.height_bound`, `depth_le`, `dist_correct` and
  `no_gate`. Use `nearest_triple` for the witnesses and `pair_lower`
  for the matching bound.
* [HoneycombOrbits](../GGT/Crystallography/HoneycombOrbits.lean)
  proves `Honeycomb.same_orbit`, `orbit_distance`, `nearest_distance`,
  `coords_dist` and `not_quasiIsometry` in grid coordinates.
* The [checks](../GGTTest/Crystallography/HoneycombOrbits.lean)
  evaluate the depth at heights $-2$ and $3$. They also prove the
  median identity at $(0,0,-2)$, one of the pair distances and the
  failure of a gate there.
