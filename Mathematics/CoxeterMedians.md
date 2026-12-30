# When does intersecting inversions give the weak meet?

**Sources.** [Gaetz and Gao, Proposition 5.1, p. 11](https://escholarship.org/content/qt0hz0g20z/qt0hz0g20z.pdf#page=12)
prove the intersection formula for right-angled Coxeter groups.
[Genevois, Proposition 8.2, pp. 139–140](https://arxiv.org/pdf/1712.01618#page=140)
checks squares in graph products. [Dos Santos, Hohlweg and Trufanov,
Proposition 3.11, pp. 11–12](https://arxiv.org/pdf/2604.18822#page=11)
use the median with the identity to find the weak meet for even
involution systems with median Cayley graph.

Take a Coxeter system. Step by multiplying on the **right** by a simple
reflection. The right weak order asks whether $v$ can be a prefix of
a reduced word for $x$, equivalently whether

$$
\ell(v)+\ell(v^{-1}x)=\ell(x).
$$

In [wall coordinates](Walls.md#coxeter-walls) this is inclusion
$N(v)\subseteq N(x)$ of **left** inversion sets. The meet of $x,y$ is a
common prefix above every common prefix. If $N(x)\cap N(y)$ is realised
by a vertex, that vertex is the meet.

## How a square gives a median

Assume the system is **right-angled**. Distinct generators either commute
or have product of infinite order. Two different steps from a vertex
towards a target can be taken in either order. Why?

Write $w=x^{-1}z$ for the remaining journey. The two steps are left
descents $s,t$ of $w$. Start a reduced word for $w$ with $s$. The
inversion $t$ occurs as $p r p^{-1}$ for a simple reflection $r$ and
a prefix $p$ of this word. The prefix is nonempty since $s\ne t$.
The [right-angled centralizer calculation](../GGT/Coxeter/Star.lean)
applied to $t p=p r$ gives $t=r$ and shows that $t$ commutes with
every letter of $p$, including $s$. The inversion product rule now
keeps $t$ a descent after removing $s$. Both routes reach $xst=xts$,
two steps closer to the target.

The [graph argument](../GGT/Metric/Quadrangle.lean) needs a connected
graph with both exact wall coordinates and the [quadrangle condition of
Bandelt and Chepoi, p. 17](https://www.math.ucdavis.edu/~saito/data/LapEig/bandelt-chepoi-metric-graphs-survey.pdf#page=17).
The walls force distances to a target to change by one along each edge.
The square condition requires two distinct neighbours closer to the target to have a
common neighbour closer still. The neighbours are distance two apart.
When they are already adjacent to the target, the target itself works.

Starting at $x$, take steps that approach both $y$ and $z$ until stuck
at $m$. Now follow a shortest route to $y$. If it takes a step, that
step increases distance to $z$. If the next step decreased it, the
square at the intervening peak would give an alternative first step
approaching both targets. Applying this argument at each subsequent
vertex forces the whole route away from $z$. Hence $m$ lies between
$y$ and $z$. It already lies between $x$ and each target, so it is a
[median](Medians.md). Wall majority gives uniqueness.

The majority of $N(x),N(y),N(1)$ is exactly $N(x)\cap N(y)$ since
$N(1)$ is empty. This gives the [weak meet](../GGT/Coxeter/Median.lean)
with no rank bound.

```lean
import GGT.Coxeter.Median

example {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hr : M.IsRightAngled) (x y : W) :
    ∃ m, cs.leftInversions m = cs.leftInversions x ∩ cs.leftInversions y := by
  obtain ⟨m, hm, _⟩ := cs.existsUnique_weakMeet hr x y
  exact ⟨m, hm.1⟩
```

The [one-vertex intersection test](RootedMedians.md) extends the median
argument to other Cayley graphs with exact walls.

## Two limits

In type A₂, $sts=tst$ has length three. The words $st$ and $ts$ cross
respectively $s,sts$ and $t,tst$. The intersection is the singleton
$\{sts\}$. A singleton inversion set would require a length-one element,
whose only inversion is simple. Thus this triple with the identity has
no median. Yet the meet exists. The identity is the only common prefix.

Even in a right-angled system, adding $st$ as a generator for distinct
simple reflections $s,t$ closes a triangle on $1,s,st$. Three edges
of length one cannot split into three pairs of integral distances to a
median, since their sum would be even. When $s,t$ commute, the added
generator is itself an involution. See the [obstructions](../GGT/Coxeter/MedianLimits.lean)
and [tests on both generating sets](../GGTTest/Coxeter/Median.lean).
