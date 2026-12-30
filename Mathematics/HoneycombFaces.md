# How large is a Rips face in the honeycomb?

**Sources.** [Jacko and Jendrol’, Theorem 1.1(i–ii)](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=2)
give the distance chromatic numbers of the infinite hexagonal
lattice at distances one and two. We use
[Graf and Porta’s cell convention, equation (7)](https://arxiv.org/pdf/1207.5989#page=6)
and [Eppstein’s two layers, §2](https://arxiv.org/pdf/0807.2218#page=2)
to prove the upper bounds by parity. The
[centre and neighbours argument](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=15)
gives the lower bound at distance two.

Measure distance by the number of edges in a shortest walk.
The [shell count](HoneycombShell.md) gives three sites one step
away and six more two steps away. How many sites can we choose
if **every pair** must be within the given distance?

| Scale | Other sites within range of one site | Largest face | Minimum colours |
| --- | ---: | ---: | ---: |
| 1 | 3 | 2 | 2 |
| 2 | 9 | 4 | 4 |

A [Rips face](RipsComplex.md) is a nonempty finite set with all
pairwise distances at most the scale. On the vertices of a connected
graph, at a nonnegative integer scale, this is exactly a nonempty
finite clique in the corresponding
[graph power](RipsChains.md). A colouring separating all pairs of
distinct vertices within range assigns different colours throughout
each face. Thus the number of colours bounds the size of every face.

## Two types and four colours

Use the two types of [site in a cell](PeriodicNets.md).
The neighbours of $A(i,j)$ are $B(i,j)$, $B(i-1,j)$ and $B(i,j-1)$.
In the [brick-wall coordinates of §3](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=4),
send $A(i,j)$ to $(i-j,i+j)$ and $B(i,j)$ to $(i-j,i+j+1)$.
These cover the even and odd coordinate sums respectively, each
exactly once. From an even site the three moves go up, left and right.

At scale one the two types give a colouring. An edge requires both
colours. At scale two take the following pairs modulo two.

$$
A(i,j)\mapsto(i,j),\qquad B(i,j)\mapsto(i+1,j+1).
$$

At either type of site, the neighbours change the colour by
$(1,1)$, $(0,1)$ and $(1,0)$ in some order. Hence the centre and
its neighbours use all four colours. Two vertices at distance two
are neighbours of a common middle vertex, so they have different
colours. Conversely the centre and its three neighbours are all
within two steps of one another. They form a four-vertex face.

This is our parity proof of the small case. Compare the general
construction in [Lemmas 4.7–4.8](https://www.lancaster.ac.uk/staff/jacko/publications/2005_JackoJendrol_hexagonal.pdf#page=11).
Lean checks the parity implication directly using the sum of the
three absolute differences in the [layer coordinates](HoneycombDual.md).

## Lean declarations

The [clique criterion](../GGT/Metric/RipsClique.lean) is
`SimpleGraph.Connected.mem_ripsComplex_iff_clique`.
In [HoneycombFaces](../GGT/Crystallography/HoneycombFaces.lean),
`Honeycomb.card_le_at_one` and `Honeycomb.card_le_at_two`
bound all faces. Use `Honeycomb.edge_face` and `Honeycomb.starAt_face`
for the witnesses, and `Honeycomb.chromatic_one` and
`Honeycomb.chromatic_two` for the optimal colour counts.

The [tests](../GGTTest/Crystallography/HoneycombFaces.lean) exclude
the four-site star at scale one and check it at scale two.
The executable check counts four colours on that star and nine
other sites within two steps at $A(0,0)$ and $B(3,-2)$.
