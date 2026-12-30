# How far away must the three sites be?

**Sources.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4),
recalls how slopes give a grid. Bandelt, Chepoi and Eppstein,
[after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10), recall the
halfspace-pair criterion for median closure. We use these results to
motivate the following distance calculation for the
[four directions on a square lattice](SquareSlopes.md).

In the [honeycomb dual](HoneycombOrbits.md), every vertex is a median
of three nearest sites. Does this happen in the four-grid as well?

## The two distances

Use the edge distance in the full integer four-grid, the sum of
absolute coordinate differences. Our sites are

$$
F(x,y)=(x,y,x+y,x-y),\qquad x,y\in\mathbb Z.
$$

Write a target as $t=(a,b,a+b+c,a-b+d)$. The integers $c,d$ measure
how far its last two coordinates depart from the prescribed sum and
difference. Put $M=\max(|c|,|d|)$.

* The nearest site lies at distance $M$.
* The smallest **closed ball centred at $t$** whose sites have $t$
  in their [median closure](MedianClosure.md) has radius
  $R=M+|c|+|d|$. Three sites in that ball already have median $t$.

Thus iterating medians cannot save any radius here. A triple of nearest
sites works exactly when the target is a site. We allow repetitions.

For example $t=(0,0,1,1)$ is one step from $F(1,0)$. The optimal radius
is three. Use $F(0,1)$, $F(0,-1)$ and $F(1,0)$, at distances three,
three and one. Their coordinatewise median is $t$.

## Constructing the witnesses

Translate by $-F(a,b)$ to put the first two coordinates at zero.
Rotating the four-grid by
$(x,y,u,v)\mapsto(-y,x,v,-u)$ preserves distances, sites and
medians. It sends $(c,d)$ to $(d,-c)$, so after at most three
quarter-turns we may take $c,d\ge0$.

Each of the two discrepancies changes by at most one per edge and
vanishes at every site. This proves the lower bound $M$ on distance
to the sites. The point $F(\min(c,d),0)$ attains it.

To obtain the median, take the following sites.

| Site | Distance to $(0,0,c,d)$ |
| --- | --- |
| $F(0,c)$ | $2c+d$ |
| $F(0,-d)$ | $c+2d$ |
| $F(M,0)$ | $M+\lvert c-d\rvert$ |

The first two coordinates have median zero. The last two triples
of entries are $(c,-d,M)$ and $(-c,d,M)$, with medians $c$ and $d$.
The largest distance is $R$.

## Why repeated medians cannot do better

Suppose sites at distance at most $r$ from $(0,0,c,d)$ generate it.
Take two halfspaces through the target. Require the first coordinate
to be nonpositive and the third to be at least $c$. The pair criterion
gives one of the starting sites $F(x,y)$ with $x\le0$ and $x+y\ge c$.
Then $y\ge c$ and $x-y\le-c$. The second and fourth coordinates
alone cost at least $c+(c+d)$. Thus $r\ge 2c+d$.

Keep the first requirement and now ask for fourth coordinate at
least $d$. The witness may change. This time $x-y\ge d$ gives
$y\le-d$ and $x+y\le-d$. The second and third coordinates cost
at least $d+(c+d)$. Taking the larger of the bounds gives $r\ge R$.

The centre matters. At $(0,0,3,1)$ the answer is seven. Shift the
centre to $(0,1,3,1)$ and each of the three displayed sites is just
six steps away. This gives a smaller enclosing ball. We make no
minimality claim for balls with movable centres.

## Lean results

* [SquareRadius](../GGT/Examples/SquareRadius.lean) proves
  `SquareRadius.nearest`, `triple`, `radius_le`, `least_radius`
  and `nearest_triple_iff`. The sites are given in grid coordinates.
  The proof uses a quarter-turn to handle signs and includes the first
  two coordinates of the target in each witness.
* The [tests](../GGTTest/Examples/SquareRadius.lean) evaluate the
  radii for $(c,d)=(0,1),(1,-1),(0,0),(3,1)$ and prove the median
  identity and the three distances for the shifted centre.
