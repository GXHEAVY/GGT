# When can one orbit visit every vertex?

[Brandon Seward, *Burnside's Problem, Spanning Trees, and Tilings*, Lemma 3.1](https://arxiv.org/pdf/1104.1231#page=7)
characterises transitive translation-like actions of the integers on a graph.
The starting point is a two-sided enumeration $e:\mathbb Z\to X$. Require
that it visits every point exactly once and that for some fixed integer $r$,

$$d(e(n),e(n+1))\le r\qquad\text{for every } n\in\mathbb Z.$$

This is precisely a [free transitive integer action by bounded permutations](../GGT/Metric/IntegerAction.lean).
Given such an action, choose a point and list its orbit. Freeness gives
injectivity, transitivity gives surjectivity, and the displacement of the
generator bounds the steps. Conversely, shift the index by $k$. This moves
each point by at most $|k|r$. We use left actions, which gives the same
shift rule for the abelian group of integers as the source's right actions.

## Allowing longer steps

On a connected graph, join distinct vertices whenever their distance is
at most $r$, taking $r\ge 1$. The [resulting graph](../GGT/Metric/DoubleRay.lean)
has a Hamiltonian double ray, a two-sided enumeration with consecutive
vertices adjacent, exactly when the original graph has an enumeration
with steps of length at most $r$. This path may have shortcuts.

The new distance is no larger than the original one. Conversely, replace
each new edge by an old path of length at most $r$. Thus the two graphs
are bi-Lipschitz equivalent. If some bi-Lipschitz model has a Hamiltonian
double ray, that model's unit steps have bounded length in the original
graph. In the formal statement we transport the model to the original
vertex set along the chosen bijection.

[Seward, Corollary 3.2](https://arxiv.org/pdf/1104.1231#page=8)
specialises this to [finitely generated groups](../GGT/GroupAction/Hamiltonian.lean).
The new graph is the Cayley graph for the finite word ball of radius $r$.
Conversely, if some finite generating set gives a Hamiltonian double ray,
the largest length of a generator in the original metric bounds the steps.

## The ray needs steps of length two

For the usual metric on the natural numbers, the [enumeration](../GGT/Examples/RayEnumeration.lean)

$$\ldots,5,3,1,0,2,4,6,\ldots$$

has step bound two. A unit-step enumeration cannot exist because the
predecessor and successor of zero would both have to be one. The
[tests](../GGTTest/Examples/Hamiltonian.lean) also check that the integer
line has a Hamiltonian double ray and that the integer group admits the
action for every finite generating family.

## An obstruction from ends

[Seward, necessity in Theorem 3.3](https://arxiv.org/pdf/1104.1231#page=8)
shows that a graph with such an enumeration has at most two ends. We
prove this direction for connected locally finite graphs. The proof
uses a [general comparison of end spaces](../GGT/Ends/Surjection.lean).

Suppose a map between two connected locally finite graphs has finite
fibres, sends adjacent vertices a bounded distance apart, and comes within
a fixed distance of every target vertex. Then the induced map on ends is
**surjective**. There is no lower bound assumed on how far apart the
images of distant vertices must be.

The [construction of the end map](../GGT/Ends/Map.lean) uses a finite cut
in the target. Enlarge it by the step bound and pull it back. The result
is finite, so the image of a sufficiently far part of a source end stays
in a single component outside the target cut.

To see why every target end occurs, consider its chosen component for
each finite cut. This component is infinite. Choose a point in it so far
from the cut that a nearby image point stays in the same component.
The chosen preimages escape every finite set as the cuts increase.
An ultrafilter refining this ordering selects one component at each
source cut because there are finitely many to choose from. The choices
are compatible, and their end maps to the one we started with.

Apply this to the [enumeration from the integer line](../GGT/Ends/Hamiltonian.lean).
The two ends of the line must cover all the target ends. We count with
extended natural numbers so infinitely many ends cannot be confused with zero.
The [nonabelian free group test](../GGTTest/Ends/Hamiltonian.lean) separates
existence of a translation-like integer action from transitivity. Such an
action exists, yet no single orbit can cover the group. The converse for
graphs with at most two ends is a separate construction.
