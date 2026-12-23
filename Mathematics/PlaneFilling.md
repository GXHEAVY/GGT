# The Dehn function of the square lattice

[Timothy Riley, *What is a Dehn function?*, Proposition 2.11 and Exercise 2.12](https://pi.math.cornell.edu/~riley/papers/What_is_a_Dehn_function/What_is_a_Dehn_function.pdf#page=7)
give the quadratic estimate and ask for the sharp upper bound. For the
standard presentation of $\mathbb Z^2$ we prove the integer formula

$$
f(n)=\left\lfloor\frac n4\right\rfloor
      \left\lfloor\frac{n+2}4\right\rfloor.
$$

Here $f(n)$ is the least uniform area bound for all null words of length
**at most** $n$. For instance a budget of seven letters allows a rectangle
of sides one and two. An eighth letter allows a two-by-two square.

## How much does it cost to collect the letters?

[The presentation](../GGT/Examples/PlaneFilling.lean) has two generators
$a,b$ and one relator $aba^{-1}b^{-1}$. This is a cyclic conjugate of
Riley's relator. An application of the relation can exchange adjacent
horizontal and vertical letters with either sign. Algebraically, inverting
a filling or conjugating it preserves the number of conjugates needed.
[Commuting powers](../GGT/Presentation/Commutator.lean) therefore costs
at most the product of the absolute exponents.

Read a null word from right to left. Let $H,V$ count the horizontal and
vertical steps. Let $l,u$ be the lowest and highest vertical levels.
The path closes, so it covers its vertical range at least twice and
$2(u-l)\le V$.

Choose a reference level $k$. Collect horizontal letters by moving each
past the accumulated vertical power. A horizontal step at level $y$ costs
at most $|y-k|$ swaps. Formally, for any suffix $w$ with displacement
$(X,Y)$ we compare $wb^{-k}$ with $b^{Y-k}a^X$. For the complete null
word $X=Y=0$, so the extra power cancels for free.

Run this estimate twice, at $k=l$ and $k=u$. Each horizontal step contributes
exactly $u-l$ to the sum of the two cost estimates. The cheaper estimate is
at most

$$
\frac{H(u-l)}2 \le \frac{HV}4 \le \frac{(H+V)^2}{16}.
$$

This also proves that the displayed relator normally generates the entire
kernel of the coordinate map.

## Why rectangles cost exactly their area

[The central extension argument in *The Dehn function of Baumslag's
metabelian group*, §2](https://pi.math.cornell.edu/~riley/papers/Baumslag_Dehn_function/Baumslag_Dehn_function.pdf#page=3)
uses the [integral Heisenberg group](../GGT/Examples/Heisenberg.lean).
In [Blachère's coordinates](https://www.impan.pl/shop/en/publication/transaction/download/product/87092#page=1)
the product is

$$
(x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
$$

Send $a,b$ to $(1,0,0),(0,1,0)$. Their commutator maps to the central
element $(0,0,1)$. Every conjugate of the relator or its inverse contributes
one or minus one to the last coordinate. Thus a product of $m$ such
conjugates [can account for at most $m$ units](../GGT/Presentation/Central.lean).
The commutator of the powers $a^i,b^j$ maps to $(0,0,ij)$, proving the
lower bound $|ij|$. Commuting the two blocks attains it.

## The integer length budget

Every null word has even length, since horizontal and vertical letters each
occur equally often with either sign. For $n=4q$ or $4q+1$ the upper bound
is therefore $q^2$. For $n=4q+2$ or $4q+3$ the largest possible even length
is $4q+2$. Rounding its squared length divided by sixteen down gives $q(q+1)$.
The rectangles with sides $q,q$ or $q,q+1$ give equality.

[The definition](../GGT/Presentation/DehnFunction.lean) counts conjugates
in the free group and works for any presentation with a finite alphabet.
[The exact theorem](../GGT/Examples/PlaneRectangles.lean) is specific to the
two coordinate generators and the stated relator. The [checks](../GGTTest/Presentation/Plane.lean)
also compare with the [linear bound for hyperbolic groups](Dehn.md).
