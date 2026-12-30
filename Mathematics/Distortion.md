# When can we fix one input in a distortion estimate?

**Source.** Druţu and Kapovich, [Definition 8.94 and Example 8.95, p. 285](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305).
We compare the displayed two-point definition with a calculation from
the origin for the square root. We use the usual nonnegative real ray
for both input and output.

How far apart can two inputs be if their images are within distance $r$
of each other? For a map $f$ between metric spaces and $r\ge 0$ write

$$
\Delta_f(r)=\sup\{d(x,y):d(f(x),f(y))\le r\}.
$$

This value may be infinite. Write $\Delta_{f,x}(r)$ for the same
supremum with $x$ fixed. In general we must take the supremum of
$\Delta_{f,x}(r)$ over **all** $x$ to get $\Delta_f(r)$.

## The square root

For $f(x)=\sqrt{x}$, fixing the origin gives exactly the quadratic
answer mentioned in Example 8.95. The inequality $\sqrt y\le r$
holds exactly for $0\le y\le r^2$, so $\Delta_{f,0}(r)=r^2$.

With two free inputs, the answer at every $r>0$ is **infinite**.
Take $x=u^2$ and $y=(u+r)^2$ for $u\ge 0$. The output gap is $r$
while the input gap is $2ur+r^2$. For instance, at radius one the
pairs of consecutive squares have gaps $1,3,5,\ldots$. At radius zero
injectivity gives $\Delta_f(0)=0$.

The linked PDF writes the square root on the whole real line.
The positive-radius calculation uses only nonnegative inputs and
therefore also applies to any extension agreeing there. The zero-radius
answer uses injectivity on the specified domain.

This map meets the [coarse Lipschitz hypothesis, Definition 8.5, p. 254](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=274).
Indeed $|\sqrt x-\sqrt y|^2\le |x-y|$, so the output gap is
at most $|x-y|+1$. The failure of the two-point quadratic bound
comes from the moving inputs.

## What restores a single origin?

For a subgroup inclusion with left-invariant word metrics, left
translation by $x^{-1}$ sends $x$ to the identity and preserves both
distances. This is the reduction in [equation (8.12)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=305).
For instance, the [Heisenberg centre](Heisenberg.md) calculation
bounds the possible exponents of central elements in a ball about
the identity. The square root lacks this translation argument.

## Lean declarations

[Distortion](../GGT/Metric/Distortion.lean) defines `Metric.distortion`
and `Metric.distortionAt` for maps of pseudometric spaces.
`distortion_le_iff` and `distortionAt_le_iff` express a nonnegative
upper bound as a statement about pairs. By `distortion_ne_top_iff`
a finite value at a given radius is equivalent to a single finite
bound valid for every such pair.

The theorem `quasiIsometricEmbedding_iff_distortion` characterises
a [quasi-isometric embedding](QuasiIsometry.md) by the two bounds

$$
d(f(x),f(y))\le A d(x,y)+B,\qquad \Delta_f(r)\le Ar+B
$$

with common constants $A\ge 1$, $B\ge 0$ for all $x,y$ and
$r\ge 0$. Use $r=d(f(x),f(y))$ to recover the reverse inequality.

[Square root](../GGT/Examples/SqrtDistortion.lean) proves
`sqrt_coarse`, `distortionAt_sqrt_zero`, `distortion_sqrt_zero`
and `distortion_sqrt`. The [tests](../GGTTest/Metric/Distortion.lean)
compare the answers at radius one, check radius zero and rule out a
quasi-isometric embedding. They also check the identity map and the
finite bound for any quasi-isometric embedding.
