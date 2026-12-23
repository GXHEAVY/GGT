# When can a quasi-isometry be moved to a bijection?

[Kevin Whyte, *Amenability, bi-Lipschitz equivalence, and the von Neumann conjecture*, Theorem 2](https://arxiv.org/pdf/math/9704202#page=2)
answers this for nonamenable uniformly discrete spaces of bounded geometry.
For finitely generated nonamenable groups, **every** quasi-isometry $f$
lies a bounded distance from a bijection $e$ such that, for a single $C>0$,

$$d(e(x),e(y))\le C d(x,y),\qquad d(x,y)\le C d(e(x),e(y)).$$

The [group statement](../GGT/Amenability/Bilipschitz.lean) uses arbitrary
finite generating families. The constants and the displacement bound can
all be taken to be natural numbers. The bijection need not preserve products.

## Matching nearby points

Our [metric proof](../GGT/Metric/BoundedMatching.lean) uses Hall's theorem.
Assume a uniform bound on ball sizes at each fixed radius in both spaces,
and the [doubling condition](Doubling.md) in the target. By quasi-isometry
invariance the source satisfies it as well.

1. Each fibre of $f$ has size at most some fixed $M$. For every finite $S$,
   $M|f(S)|\ge |S|$. Repeated doubling gives a fixed radius $r$ such that
   the $r$-neighbourhood of $f(S)$ has at least $|S|$ points.
2. Give each $x$ the finite set of candidates in the ball about $f(x)$ of
   radius $r$. The preceding count is Hall's condition. It supplies a nearby
   injection, even for a quasi-isometric embedding.
3. Apply the argument to a coarse inverse. If this second injection sends
   $y$ to $x$, then $f(x)$ is still uniformly close to $y$. The relational
   Schröder–Bernstein theorem combines the injections into a bijection using
   only pairs that satisfy the common distance bound.

The triangle inequality shows that this bijection remains a quasi-isometry.
Uniform discreteness enters here. If distinct points have distance at least
$a>0$, then $Ad+B\le (A+B/a)d$ for all nonzero distances $d$. Apply this in
both spaces. Injectivity ensures that distinct points stay distinct. The
metric theorem returns Mathlib's `LipschitzWith` and `AntilipschitzWith`.

## Two finite-index embeddings

[Whyte's example following Theorem 2](https://arxiv.org/pdf/math/9704202#page=2)
shows what can go wrong for amenable groups. Multiplication by two on
$\mathbb Z$ is a quasi-isometry. If a bijection stayed within distance
$N$ of it, the preimages of $[-4N,4N]$ would all lie in $[-3N,3N]$.
For a positive integer $N$ this would fit $8N+1$ points into $6N+1$ places.
The [formal example](../GGT/Examples/IntegerDilation.lean) rules out
every finite bound. The identity still gives a bi-Lipschitz equivalence
of the integers with themselves.

For $F_2\hookrightarrow F_2\times H$ with $H$ finite, the image again
has finite index, but the free group is nonamenable. The
[regression examples](../GGTTest/Amenability/Bilipschitz.lean) show how
to obtain a bijection at bounded distance from that particular inclusion.

## Changing a free factor

[Whyte, corollary to Theorem 2](https://arxiv.org/pdf/math/9704202#page=2)
says that if $A$ and $C$ are nonamenable quasi-isometric finitely generated
groups, we may replace $A$ by $C$ in $A*B$. The two free products remain
nonamenable and are quasi-isometric. Each contains a nonamenable subgroup.
We use the [combined generating family](../GGT/Metric/FreeProduct.lean)
and obtain a bi-Lipschitz bijection. In these metrics the formal result
allows even an infinite generating family for the unchanged factor $B$.

Why does a bijection that ignores multiplication extend across a free
product? First make the bijection $e:A\to C$ fix the identity by translating
the target. Suppose the current word represents $x\in A*B$. Let $p(x)$
be its projection to $A$, obtained by killing the other factor.
When appending $a\in A$, append the following letter to the output in $C*B$.

$$e(p(x))^{-1}e(p(x)a).$$

Copy letters from $B$ unchanged. Consecutive increments in $C$ telescope,
so multiplying two adjacent letters first has no effect on the answer.
The [formal construction](../GGT/Metric/FreeProductMap.lean) uses the
universal property of the free product to act on pairs of input and
output words. The projection of the output is $e(p(x))$. This lets the
reverse construction with $e^{-1}$ undo every step. The same argument
works when we change both factors.

A step by a generator in $A$ costs at most the Lipschitz constant of $e$,
since its projection is still a generator step. A step in $B$ costs at
most one. A shortest word now bounds the distance between any pair of
images. Apply this also to the inverse. The
[corollary](../GGT/Amenability/FreeProductMetric.lean) follows by first
applying the bounded perturbation theorem to the changing factor.

The [examples](../GGTTest/Amenability/FreeProductMetric.lean) allow us
to replace $F_2$ by $F_2\times H$ for any finite group $H$. They also
show why arbitrary quasi-isometric factors do not suffice. Any map
$C_2\to C_3$ is a quasi-isometry because both groups are finite. Yet
$C_2*C_2$ is amenable and $C_3*C_2$ is nonamenable by the
[free product criterion](../GGT/BassSerre/ProductAmenability.lean).
