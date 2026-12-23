# How far can a short word travel in the centre?

[Blachère, Theorem 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/87092)
studies the word metric on the whole discrete Heisenberg group. Here we compute
it on the centre. [Löh, §5.1, p. 127](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=135)
asks for the growth degree with a central generator included. We count first
with just the two horizontal generators and then change generators.

## The centre records area

In our [coordinates](../GGT/Examples/Heisenberg.lean), multiplication is

    (x,y,z) · (u,v,w) = (x+u, y+v, z+w+xv).

Write a = (1,0,0), b = (0,1,0) and c = [a,b] = (0,0,1).
Forgetting z gives a homomorphism to the square lattice. Its kernel is the
centre, since commuting with a forces y = 0 and commuting with b forces x = 0.

With a and b as generators, [`central_length_iff`](../GGT/Examples/HeisenbergCentre.lean)
says that the radius-r ball contains cᵏ precisely when

    |k| ≤ ⌊r/4⌋ · ⌊(r+2)/4⌋.

A word for cᵏ projects to a closed path. Each conjugate of the plane's
commutator relator or its inverse contributes one unit of signed area, so
the [square lattice filling bound](PlaneFilling.md) bounds |k|.

Conversely take the two side lengths m and n on the right. For 0 < k ≤ mn,
divide k−1 by m to get k = mq+t with q < n and 1 ≤ t ≤ m. Trace q full rows
of width m and one row of width t. The word

    a^m b^q a^(-(m-t)) b a^(-t) b^(-(q+1))

has length at most 2(m+q+1) ≤ r and represents cᵏ. Reverse the path for
negative k and use the empty word for zero. For example, a four-by-four
square with one corner removed gives area 15 in 16 steps. At radius 15
the maximum is only 12.

## Why three coordinates give degree four

[`coordinates_le` and `length_le_of_coordinates`](../GGT/Examples/HeisenbergGrowth.lean)
place the box with coordinate bounds r, r and r² between the balls of radii
r and 6r. A step can change the third coordinate by at most the current
horizontal displacement. For the reverse inclusion, write a point as
bʸ aˣ cᶻ. The first two factors cost at most 2r together and the central
factor costs at most 4r by the radius test.

The box has (2r+1)²(2r²+1) points. Thus `polynomialGrowth` gives degree
four for every finite generating family. By [growth comparison](QuasiIsometry.md),
`no_embedding_in_three_space` rules out any quasi-isometric embedding into ℤ³.
Also, c^(r²) costs at most 4r in the group and r² in the centre with generator c.
This proves `central_distorted` for the inclusion after any finite changes
of generators. The exact radius test uses the original pair a,b.

[Lean examples](../GGTTest/Examples/Heisenberg.lean) check the negative exponent
−15, a box count and the two obstructions.
