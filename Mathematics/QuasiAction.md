# How much of an action survives a change of space?

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Definition 8.10](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=276),
[Definition 8.58](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293),
[Definition 8.60](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294)
and [equation (8.9) and Lemma 8.63](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294)
give the conventions, transport formula and preservation theorem.
We allow pseudometrics and keep track of errors when the original
multiplication law already holds only up to bounded distance.

## Translate and round down

Translate the integer line by $g$ and round down to an even integer.
Write $q_g$ for the result. Starting at zero, two successive steps of
size one leave us at zero. A single step of size two takes us to two.
Even $q_0$ moves every odd integer.

These maps still form a **quasi-action**. They come from the translation
action by taking the identity as the change of coordinates and rounding
as its coarse inverse. The [integer tests](../GGTTest/Metric/QuasiAction.lean)
check both failures of equality and the positive conclusions below.

## One bound for all products

Let a group $G$ index maps $p_g$ on a pseudometric space $Y$.
Require constants $L \ge 1$ and $B,E,S \ge 0$ such that for all $g,h,x,y$,
$$
\begin{aligned}
d(p_g x,p_g y)&\le Ld(x,y)+B,\\
d(p_1 x,x)&\le E,\\
d(p_{gh}x,p_g(p_h x))&\le S.
\end{aligned}
$$
A [finite distance](QuasiIsometry.md#when-do-maps-have-the-same-effect)
for each product separately would allow the bound to grow with $g,h$.

Why can we omit a separate quasi-isometry assumption?
Applying $p_{g^{-1}}$ after $p_g$, or in the reverse order, moves a point
by at most $S+E$. Both maps satisfy the first estimate. This gives the
source's coarse inverses with common constants after increasing the
additive bound. It also bounds $d(x,y)$ by
$L d(p_g x,p_g y)+B+2(S+E)$ and gives a density radius of $S+E$.
Conversely, the source's uniform quasi-isometries give the first
estimate directly.

## Transport

Take a [quasi-isometry](QuasiIsometry.md) $f:X\to Y$ and any coarse
inverse $u:Y\to X$. Suppose each composite moves points by at most $R$.
Then
$$
q_g(x)=u(p_g(f(x)))
$$
is a quasi-action on $X$. In Lean we assume the two distance estimates
for $f$ and the two composite bounds. The bound on $fu$ already gives
coarse density. The reverse estimate for $f$ supplies a bound
$d(uy,uz)\le C d(y,z)+D$ by comparing $fuy$ and $fuz$ with $y$ and $z$.

The upper estimate for $q_g$ follows by composition. The identity
error is at most $CE+D+R$. To compare $q_{gh}$ with $q_g q_h$,
first pay $S$ for the original product. Inserting $fu$ before applying
$p_g$ costs at most $LR+B$. Applying $u$ to the two outputs therefore
gives a product error at most $C(S+LR+B)+D$.

Two properties pass from $p$ to $q$.

- **Metric properness.** For each point and radius only finitely many
  elements move that point by at most the radius. A bounded move of $x$
  by $q_g$ gives a bounded move of $f(x)$ by $p_g$, using the upper
  estimate for $f$ and the error of $fu$.
- **Coboundedness.** Some orbit comes within a fixed radius of every
  point. If $y$ is its centre, use $u(y)$ as the new centre. Choose $g$
  so that $p_g y$ is close to $f(x)$. Replacing $y$ by $f(u(y))$ costs
  at most $LR+B$ after applying $p_g$. Now apply $u$ and compare $u(f(x))$
  with $x$.

Both properties together give a geometric quasi-action. The
[orbit theorem for isometric actions](MetricSvarcMilnor.md) assumes an
exact action, so that theorem cannot be applied directly to the rounded maps.

## Lean

In [QuasiAction](../GGT/Metric/QuasiAction.lean), start with
`Metric.QuasiAction`. Its `inverse_bound` and `bounds` give uniform
estimates. Use `Metric.QuasiAction.transport`,
`Metric.QuasiAction.MetricallyProper.transport` and
`Metric.QuasiAction.Cobounded.transport` with the same pair of maps.
