# How much boundary does a finite set need?

**Sources.** [Druţu and Kapovich, Propositions 8.90–91, pp. 283–284](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=303)
give the diameter and growth bounds. We use the sharper ball count of
[Correia and Troyanov, Corollary 3.5 and proof of Theorem 3.6, pp. 8–10](https://arxiv.org/pdf/2308.15376#page=8)
and their [outer boundary argument (3.22), p. 13](https://arxiv.org/pdf/2308.15376#page=13).

Take a group with a finite generating family. Use right steps by the
generators and their inverses, ignoring loops. Fix a finite vertex set $F$.
An edge leaving $F$ has an endpoint inside and one outside. Let $B$ be
**either** the set of all inside endpoints **or** the set of all outside
endpoints. Count vertices once, even if several edges meet there.

This is the distinction in [Druţu and Kapovich, Definition 1.43, p. 16](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=36).
The proof of Proposition 8.90 follows an exit to the next vertex outside.
Keeping the last vertex inside gives the inner version. The [halfspace
boundary](GateImage.md) uses inside endpoints, and the [Følner test](Foelner.md)
uses outside ones. No convexity is required here.

- In an **infinite** group, if every pair in $F$ has word distance at
  most $d$, then $|F|\le (d+1)|B|$.
- In **any** group, if the closed [word ball](SchreierBalls.md) of
  radius $r$ has at least $2|F|$ elements, then $|F|\le 2r|B|$.

For example, a singleton in the integer line has one inside endpoint and
two outside ones. The first bound is sharp for the inside choice at $d=0$.
A whole nonempty finite group has empty boundary and cannot satisfy the
ball hypothesis. Both inequalities include the empty set.

## Following an exit

For a group element $g$, at most $|g|\,|B|$ starting points $x$ of $F$
have $xg$ outside $F$. Here $|g|$ is word length. Follow a shortest word
one letter at a time. If two successive prefixes are $a,b$, an exit
takes $xa$ inside to $xb$ outside. At this step either chosen endpoint
determines $x$ by cancellation. There are at most $|B|$ such starting
points per step. Every point that ends outside must exit at least once.

Correia and Troyanov multiply on the left. Inversion takes $yx$ to
$x^{-1}y^{-1}$ and preserves the symmetric word length. In a
[Heisenberg group](Heisenberg.md) with the standard generators $a,b$,
the vertex $ab$ is adjacent to $a$ whereas $ba$ is not. The choice of
side in the calculation matters.

In an infinite group take $g$ of length $d+1$. Every $x$ in $F$ goes
outside since the distance from $x$ to $xg$ is $d+1$. This proves the
first bound.

## Counting the same pairs twice

Take any finite set $T$ of elements of length at most $r$. For each $x$
in $F$ at most $|F|$ choices of $g$ in $T$ keep $xg$ inside. For each
$g$ at most $r|B|$ choices of $x$ leave. Counting pairs gives

$$
|F|\max(0,|T|-|F|) \le |T|r|B|.
$$

Take $T$ to be the ball in the second assertion. At least half its
elements move each $x$ outside. Cancelling the positive ball size yields
the Coulhon–Saloff-Coste bound with factor $2r$. Proposition 8.91 has
an additional factor for the number of generators. For nonempty $F$ in
an infinite group there is a first radius whose ball contains **strictly**
more than twice as many points as $F$. The multiplied bound also works
at equality. The radius
can depend on $F$, so this estimate alone gives no [uniform expansion](Doubling.md).

## Lean declarations

[Isoperimetry](../GGT/Growth/Isoperimetry.lean) defines `IsVertexBoundary`
in `Group.Generators`. Use `ncard_right_escape_le` for one translate,
`ncard_le_diameter_boundary` for the diameter bound and
`ncard_mul_sub_le_boundary` for the pair count. The radius versions are
`ncard_le_growth_boundary` and `existsUnique_growth_boundary`.
[Tests](../GGTTest/Growth/Isoperimetry.lean) cover the empty set, a
singleton, the equality hypothesis and the noncommuting steps.
