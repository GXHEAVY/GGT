# Is the honeycomb quasi-isometric to its dual?

**Sources.** Löh,
[Proposition 5.2.4(1)](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=139)
and [Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141),
compares growth under embeddings and classifies integer lattices up to
quasi-isometry. We apply this argument to Eppstein's
[two layers, §2](https://arxiv.org/pdf/0807.2218#page=2) and Nica's
[Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12).

The [height calculation](HoneycombOrbits.md) shows that the principal
copy of the honeycomb misses points by arbitrarily large distances.
A different map might have a much larger image. Can we find a
[quasi-isometry](QuasiIsometry.md) to the dual?

**No.** There is no quasi-isometric embedding even in the reverse
direction, from the dual into the honeycomb. A quasi-isometry in the
forward direction would supply such an embedding by taking a quasi-inverse.

## Dropping a coordinate

In the integer grid of dimension $n+1$, take the induced graph on points
of coordinate sum zero or one. Use path distances throughout. Both the
full grid and the [two layers](HoneycombDual.md) have distance given
by the sum of absolute coordinate differences.

Let $p$ forget the first coordinate. It is onto the grid of dimension $n$.
Prepend the negative sum of any tuple to get a lift of height zero.
In fact there are precisely two lifts, one at each height, a single step
apart. If $D$ is distance in the layers and $d$ is distance in the smaller grid,

$$
d(px,py) \le D(x,y) \le 2d(px,py)+1.
$$

Indeed, dropping the first coordinate saves exactly its absolute
difference. That difference is at most the absolute change in height plus
the absolute change in the sum of the retained coordinates, hence at most
$1+d(px,py)$. So $p$ is a quasi-isometry. For $n=0$ it sends an edge to a point.

## Counting independent directions

A grid of dimension $m$ admits a quasi-isometric embedding into these
two layers **exactly when $m\le n$**. Here is how to use the
[lattice rank theorem](../GGT/Growth/LatticeMetric.lean). For the
lattice of rank $k$, take all simultaneous unit steps, allowing each
coordinate to change by $-1,0,1$ independently. One grid step is
allowed, and a simultaneous step costs at most $k$ grid steps.
Thus the two metrics are quasi-isometric, including the one-point case.

Compose with $p$ and the changes of metric. An embedding gives an
embedding of lattices, so polynomial growth forces $m\le n$.
For the growth calculation see [polynomial growth](GrowthTypes.md) and
[integer lattices](FiniteIndexGrowth.md). Conversely, when $m\le n$,
embed by padding with zeros and use a
quasi-inverse to $p$.

The honeycomb lies in three coordinates and has rank two in this sense.
Its dual is the full grid of rank three. Changing the exact wall map
or the basepoint preserves this obstruction by the
[isomorphism of duals](DualRelabel.md). Here the dual always uses the
choices differing from a vertex on finitely many walls. The argument
allows an isometric embedding of the honeycomb into the dual, as the
principal copy illustrates.

## Lean results

* [GridRank](../GGT/Metric/GridRank.lean) gives
  `IntegerGrid.drop_surjective`, `drop_bounds`, `drop_quasi`,
  `cube_bounds`, `lattice_grid` and `grid_embeds_diamond_iff`.
  The grid uses the vertex metric and the group uses the word metric.
* [HoneycombRank](../GGT/Crystallography/HoneycombRank.lean) proves
  `Honeycomb.no_dual_embedding` and `no_quasiIsometry_to_dual` for any
  wall map counting each distance exactly.
* The [tests](../GGTTest/Crystallography/HoneycombRank.lean) are proofs
  for the edge, the plane and the concrete honeycomb wall map in both
  directions.
