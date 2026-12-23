# How many finite subgroups can a hyperbolic group have?

[Meintrup and Schick, Lemma 6(a) and Corollary 8](https://arxiv.org/pdf/math/0209163#page=3)
give a uniform orbit bound and finiteness up to conjugacy. We use centres
of enclosing balls to obtain the bound below. We only need vertices and
the four-point inequality. The fixed point theorem about Rips complexes
in the same paper is outside this argument.

## A small orbit

Let a group preserve adjacency in a connected graph with Gromov product
error δ. Suppose one orbit is bounded. Pick a smallest integer R such that
a ball of radius R about some vertex contains that orbit. Every translate
of its centre is another centre of the same radius.

Take any two centres x and y at distance d. Choose a vertex m halfway along
a shortest walk between them, rounding down. Both distances from m to the
endpoints are at most (d+1)/2. Some point z in the orbit has distance at
least R from m, since otherwise we could decrease the radius. The four-point
inequality gives

    d + dist(m,z) ≤ max(dist(x,m) + dist(y,z), dist(x,z) + dist(m,y)) + 2δ
                  ≤ (d+1)/2 + R + 2δ.

Cancelling R yields d ≤ 4δ + 1. Therefore the orbit of a centre has diameter
at most 4δ + 1. The [graph theorem](../GGT/Metric/OrbitCentre.lean) needs
neither local finiteness nor a finite acting group. In the [two-vertex test](../GGTTest/Tree/FiniteSubgroups.lean)
the full vertex set has two centres one step apart even though δ = 0.

## One conjugator for a whole subgroup

A finite subgroup H acts by left multiplication on the Cayley graph. Apply the
orbit bound to obtain x. For every h in H, the distance from x to hx is the
word length of x⁻¹hx. Thus the whole conjugate x⁻¹Hx lies in one ball about
the identity. Its radius depends only on the metric.

With a finite generating family, this ball has only finitely many subsets.
The [group results](../GGT/GroupAction/FiniteSubgroups.lean) give the following
consequences for a word-hyperbolic group.

* `finite_subgroup_classes` counts conjugacy classes via the action on subgroups.
* `bounded_finite_subgroups` gives a uniform bound on the orders of finite subgroups.
* `bounded_torsion` and `finite_torsion_classes` apply the same argument to
  cyclic subgroups and their generators.

The theorem allows infinitely many conjugates of one subgroup. It gives
no procedure for deciding which subgroups in the ball are conjugate.
