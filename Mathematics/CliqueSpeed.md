# Can a quasi-isometric ray reach more directions than a geodesic?

**Source.** Krön and Möller,
[Definition 3.8, p. 1002](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9),
require a simple ray whose ambient distances are bounded below by
a positive multiple of path distance. Here we use a
[quasi-isometric embedding](QuasiIsometry.md) of the natural numbers.
This allows bounded jumps, repeated vertices and additive errors.

**Yes.** In the [interval chain](CliqueChain.md), consider the cliques
$A_n=[n,2n+1]$. In the simplex graph their distances satisfy

$$
|n-m|\le d(A_n,A_m)\le 3|n-m|.
$$

Distance to the empty clique is $n+2$, giving the lower bound by
the triangle inequality. From $A_n$ delete $n$ and insert $2n+2$
and $2n+3$. This costs three steps. Concatenating gives the upper
bound. For example, $A_2$ and $A_3$ differ on $2,6,7$.

For each $m$, the chosen component outside the radius-$m$ ball
contains $A_m$. By nesting it contains every $A_n$ with $n\ge m$.
Thus this embedding reaches the direction even though no geodesic
ray from the empty clique can do so. The latter follows from the
[visibility criterion](Visible.md) and the absence of infinite
cliques in the base graph.

The inequalities concern the sampled cliques. In the
[layer example](Sublinear.md), even this more permissive test fails.

[CliqueSpeed](../GGT/Examples/CliqueSpeed.lean) proves `radius`,
`jump`, `bounds`, `embedding` and `reaches` in `CliqueChain`.
The [tests](../GGTTest/Ends/SpeedTest.lean) combine the conclusions
and compute the size of the symmetric difference for $n=2$.
