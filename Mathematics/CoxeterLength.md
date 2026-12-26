# Two shortest words, one point on a sphere

Mathlib defines [Coxeter length](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Length.lean)
using words in simple reflections. Its [word metric](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Group/WordMetric.lean)
also allows formal inverses. We compare these conventions and apply
[Mathlib's braid relation](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Basic.lean#L504-L512)
to the smallest example with a braid of length three.

## Does allowing inverses change the length?

Each simple reflection is its own inverse. Erasing signs preserves the
product and the number of letters. Conversely, attach positive signs to
a reduced expression. These two conversions prove equality of the minima,
even for infinitely many simple reflections.

In [the comparison module](../GGT/Coxeter/WordLength.lean),
`CoxeterSystem.generators_wordLength` identifies the two lengths.
By `generators_isGeodesic_iff`, a signed word is geodesic precisely when its
unsigned word is reduced.

## What happens in type A₂?

Write $s$ and $t$ for simple reflections 0 and 1. The braid relation gives
$sts=tst$. Could a shorter expression represent the same element?

Length has the parity of any expression, so only length one could work.
Send $s$ to the swap of 0 and 1 and $t$ to the swap of 1 and 2. These
permutations satisfy the defining relations and hence give a homomorphism.
The image of $sts$ swaps 0 and 2, which rules out both one-letter words.
No faithfulness assumption on this action is needed.

The [type A₂ proof](../GGT/Coxeter/TypeA2.lean) works for any system with
Mathlib's matrix $A_2$. The [examples](../GGTTest/Coxeter/WordLength.lean)
place the common element on the third sphere, check a mixed-sign word and
instantiate the result on the presented group itself. Counting reduced
expressions would count that element at least twice. These spheres use the
group and its simple reflections. A graph on the root lattice has different
vertices and steps.
