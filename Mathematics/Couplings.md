# When do two groups admit a common space?

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[§4.5, Definitions 4.5.1 and 4.5.5, Proposition 4.5.3 and Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=121)
supplies the criteria and the argument from translates. We give a different
construction of the space in the converse direction.

For finitely generated groups G and H, [the dynamic criterion](../GGT/GroupAction/DynamicCriterion.lean)
equates [quasi-isometry](QuasiIsometry.md) with either kind of coupling below. We write the
right action as a second left action by letting h act by the original right
translation by h⁻¹. This preserves the orbits and the finiteness conditions.

## Choosing a comparison map

A [set-theoretic coupling](../GGT/GroupAction/Coupling.lean) has two commuting
actions on a nonempty set. A common subset K meets every orbit for each action.
Only finitely many translates by each group overlap K, counted by translating
elements. Each translate of K by one group is covered by finitely many
translates by the other.

Fix x in the space. Match g to any h for which g⁻¹ h⁻¹ x lies in K.
Moving one generator at a time, we can return to K using one of finitely
many moves in the other group. Two ways of returning differ by an overlap.
This bounds the word distance between matches by an affine function of the
distance between inputs. Exchanging the groups gives the reverse bound.
Every h has a match, so the same overlap bound makes the chosen map coarsely
onto. The proof works for any two finite generating families.

For a [topological coupling](../GGT/GroupAction/TopologicalCoupling.lean)
the space is nonempty and locally compact, and the commuting actions are
proper and cocompact by homeomorphisms. Compact neighbourhoods project to
neighbourhoods in the compact orbit spaces. Combining finite subcovers gives
one compact K meeting all orbits. Properness applied to K and its translates
supplies both finiteness conditions.

## Constructing a coupling

Given a quasi-isometry f, choose u taking y to a point mapping uniformly
close to y. Keep [all such pairs subject to a fixed bound](../GGT/GroupAction/CouplingMaps.lean)
on the two distances

- a = d(x, u(y)),
- b = d(y, f(x)).

For all x and y require a ≤ Cb + C and b ≤ Ca + C. A large enough C
works by the quasi-isometry inequalities. G acts by precomposition on f
with left translation by g⁻¹ and by left multiplication by g on u. H acts
with the roles exchanged. The output translation printed on
[PDF page 125](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=125) is on the right.
This need not preserve a left-invariant word metric, since it conjugates
the group difference. Left translation preserves both bounds.

Give the groups the discrete topology and the maps pointwise convergence.
[Bounding both values at the identity](../GGT/GroupAction/CouplingTopology.lean)
confines every coordinate to a finite ball. The bounds are closed conditions
in a product of compact sets, so these neighbourhoods are compact. Each
action can bring one identity value to the identity and the other then
has length at most C. This proves cocompactness. Each identity coordinate
has finite image on compact sets, giving properness of its translating action.

## Uniform lattices

[Löh, Definition 4.5.8 and Corollary 4.5.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=126)
apply this to [discrete cocompact subgroups](../GGT/GroupAction/UniformLattice.lean)
of one locally compact topological group. Left and right translations commute.
Inversion converts left translates into right translates. Near each point
choose a neighbourhood so small that differences of two members lie in an
identity neighbourhood isolating the subgroup identity. Each such neighbourhood
contains at most one subgroup member, so each compact set meets the subgroup
in finitely many points. No Hausdorff assumption is needed. Finite generation
of both subgroups enters when we deduce quasi-isometry.

[Examples](../GGTTest/GroupAction/Coupling.lean) include a group coupled to
its quotient by a finite normal subgroup. The [lattice checks](../GGTTest/GroupAction/UniformLattice.lean)
separate the construction of a coupling from the comparison of word metrics.
