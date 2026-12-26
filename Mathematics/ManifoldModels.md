# Which metrics can a compact manifold carry?

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.11 and Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
use the metric on the universal cover to obstruct geometric structures.

A [RiemannianCover](../GGT/Manifold/Models.lean) records a locally isometric
universal covering with an n-dimensional Riemannian metric upstairs.
Flatness means that this space is isometric to Euclidean n-space.
Hyperbolicity means that it is isometric to real hyperbolic n-space.
These are the model-space definitions. We do not use or prove a
characterisation by sectional curvature.

## The two models

For the [Euclidean comparison](../GGT/Manifold/EuclideanLattice.lean),
cast each coordinate of an integer vector to a real number. In the cube
generating family the word distance is the largest coordinate difference
in absolute value. Rounding down in every coordinate moves a point by
at most one in this supremum metric. Finite-dimensional norm comparison
gives the quasi-isometry with the Euclidean metric. This works in rank zero.

For [real hyperbolic space](../GGT/Manifold/HyperbolicSpace.lean) use
upper half-space. [Felikson, Figure 126](https://www.maths.dur.ac.uk/users/anna.felikson/Geometry/Geometry24/notes.pdf#page=141)
gives the three-dimensional model. Our formula in dimension n + 1 is

$$
\cosh d((x,s),(y,t)) = \frac{\|x-y\|^2+s^2+t^2}{2st},
\qquad x,y\in\mathbb R^n,\quad s,t>0.
$$

Project into the upper half-plane by replacing the horizontal coordinate
with its distance from a fixed horizontal point. This decreases distances
and preserves those from a point directly above that fixed point.
The plane triangle inequality therefore proves the formula defines a
metric in every positive dimension. We use a point in dimension zero.

## The obstructions

Fix a compact base and a basepoint. Compose the [orbit map](UniversalCovers.md)
with the given isometry. In the flat case we can also follow by a quasi-inverse
of the lattice inclusion. If the fundamental group fails either Euclidean
comparison, no compatible metric admits a Riemannian universal cover
isometric to Euclidean n-space. The analogous comparison with hyperbolic
n-space gives the hyperbolic obstruction.

The [two obstruction theorems](../GGT/Manifold/Models.lean) apply to every
smooth structure for which the indicated metric and covering data are supplied.
The topology stays fixed, so the fundamental group stays fixed.
[Löh, Corollary 4.4.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=120)
states the smooth formulation. We do not construct a Riemannian universal
cover from a smooth metric on the base. For example, to exclude a flat
covering model on a surface one can disprove quasi-isometry with the rank-two
lattice. The [public checks](../GGTTest/Manifold/Models.lean) apply each
obstruction independently.
