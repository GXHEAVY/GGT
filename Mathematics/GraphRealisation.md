# From a graph to a geodesic space

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.3.6 and Propositions 4.3.8–9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=108)
give the distance formula and the construction of geodesic models.
Here are the details of the metric and geodesic checks.

## What is glued?

Take a graph in which every pair of vertices can be joined by a walk.
This includes the empty graph. A [label](../GGT/Metric/GraphRealisation.lean)
consists of two endpoints at graph distance at most one and two nonnegative
lengths adding to that distance. Thus a point at parameter t on an edge
has lengths t and 1 − t. A vertex can always use two copies of itself and
two zero lengths.

Compare labels by considering the following routes.

* Choose one endpoint of each label. Add the length to the first endpoint,
  the graph distance between the chosen vertices and the length from the
  second endpoint. There are four such choices.
* If a permutation matches the endpoints, also allow the absolute difference
  of corresponding lengths. This is travel along one edge.

Take the least cost. Two routes through vertices can be shortened to one,
because going through their common point costs at least the distance between
its chosen endpoints. A direct segment followed by an exit through a vertex
costs at least the length to that vertex. Two direct segments compose using
the triangle inequality on the real line. These give the triangle inequality
before we identify labels at distance zero.

[EdgePoint.point_eq_iff](../GGT/Metric/GraphIntervals.lean) describes exactly
the identifications. Either the lengths and vertices match up to permutation,
or the points describe a common vertex. The distance to an endpoint equals
the recorded length. Its change gives a lower bound on travel distance,
so a direct route always minimises when available. For example, travelling
from parameter 1/4 to parameter 1/4 on the reversed edge costs 1/2.

## Why are there geodesics?

Each edge is an isometric copy of the unit interval. Follow the minimising
route, taking a shortest vertex walk in the middle if required. Joining these
pieces gives [a path of speed at most one](../GGT/Metric/ShortPath.lean).
Its travel time equals the distance. A shortcut on any subinterval would
contradict that equality, so the [whole interval maps isometrically](../GGT/Metric/GraphGeodesic.lean).
Vertex distances are unchanged and every point lies within one of a vertex.
Consequently the inclusion is a quasi-isometry even without local finiteness.

## Approximating a quasi-geodesic space

For fixed constants c and b, increase b by one if necessary to have b positive.
The [proximity graph](../GGT/Metric/GeodesicModel.lean) joins distinct points
at distance at most 2b. Sampling each quasi-geodesic at spacing b/c gives
at most (d + b)c/(b/c) + 1 steps for endpoints at distance d. Conversely,
a walk of length n gives d ≤ 2bn. The vertices thus realise the required
quasi-isometry to a geodesic space in the same universe.

[Public checks](../GGTTest/Metric/GraphRealisation.lean) include the
edgeless case, reversed parameters and zero initial additive error.
For an application of uniform quasi-geodesic constants to group actions,
see [metric Švarc–Milnor](MetricSvarcMilnor.md).
