# How do height and width change under finite index?

**Sources.** Hruska and Wise,
[Definition 4.1, p. 1960](https://msp.org/gt/2009/13-4/gt-v13-n4-p03-s.pdf#page=16),
count left cosets and test all pairs for width. Gitik, Mitra, Rips
and Sageev, [Definitions 0.1–0.3](https://mathweb.tifr.res.in/~mahan/width.pdf#page=1),
count essentially distinct conjugates using right cosets. Inverting
$Hg$ gives the left coset $g^{-1}H$ with stabiliser $g^{-1}Hg$.
Abbott and Martínez-Pedroza,
[Lemma 5.5, p. 22](https://arxiv.org/pdf/2404.16628#page=22),
bound the loss of vertices under refinement. For nested subgroups of
one ambient group we can count every lift.

## Counting cosets

Let $A\le G$. The stabiliser of the left coset $xA$ under left
translation is $xAx^{-1}$. Distinct cosets count separately even
when their stabilisers coincide.

* Height is the largest size of a finite family of distinct cosets
  whose stabilisers have infinite common intersection.
* Width uses the same count but asks for infinite intersection
  for each pair of stabilisers, including each stabiliser with itself.

Use zero if no nonempty family qualifies and infinity if the sizes
are unbounded. Height is at most width. A finite subgroup has both
values zero. Testing only distinct pairs would admit a singleton
even for the trivial subgroup. For infinite subgroups the diagonal
condition is automatic.

## The exact factor

Let $A\le B\le G$ and $d=[B:A]<\infty$. **In the same group $G$,
passing from $B$ to $A$ multiplies height and width by $d$.**
An unbounded value stays unbounded. Lean states this using every
natural upper bound $n$. For either invariant, $A$ has bound $n$
exactly when $B$ has bound $\lfloor n/d\rfloor$. No finite generation
or normality is required.

Project $G/A$ onto $G/B$. Every fibre has $d$ elements. A finite
family upstairs and its image downstairs have pointwise stabilisers
that are infinite simultaneously. Indeed, fixing all the chosen lifts
implies fixing their images. Conversely, an element fixing the images
can only send each lift into its own finite fibre. There are finitely
many possible lists of destinations. For any one list the elements
realising it form a coset of the pointwise stabiliser of the lifts,
if there are any. Thus an infinite stabiliser downstairs forces an
infinite one upstairs.

Apply this argument to the whole family for height, or to each
pair for width. Two different lifts can project to the same point.
This is where testing the diagonal is useful. Any qualifying family
upstairs has size at most $d$ times that of its image. Conversely,
taking every lift of a qualifying family downstairs attains this
factor. This is the extra step beyond a [bound on the number of partners](MatchFibres.md) for a general relation.

## The integer plane

The whole plane has one coset and infinite stabiliser. The subgroup
with even first coordinate has two cosets, both with the same
infinite stabiliser. Its height and width are exactly two. The horizontal axis has infinitely many parallel cosets
with identical infinite stabiliser. It has no finite bound for either
count. More generally, for an infinite normal subgroup both counts
equal its index, including infinite index.

## Lean

[FiniteLifts](../GGT/GroupAction/FiniteLifts.lean) proves
`MulAction.infinite_fixingSubgroup_image_iff` for an equivariant
map when the chosen finite set has finite saturation, meaning the
preimage of its image is finite. `Subgroup.ncard_quotientMapOfLE_preimage`
counts the lifts, used here with finite index and finite families.

[HeightWidth](../GGT/GroupAction/HeightWidth.lean) defines
`Subgroup.HeightLE` and `Subgroup.WidthLE` using pointwise
stabilisers. The main results are `heightLE_iff_div` and
`widthLE_iff_div`. The [plane tests](../GGTTest/GroupAction/HeightWidth.lean)
check the two values at every proposed bound, the unbounded axis
and the singleton convention. See [coset intersections](CosetIntersection.md)
for the metric interpretation with finite generating families.
