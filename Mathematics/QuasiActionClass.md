# Can a geometric action have full kernel in the quasi-isometry group?

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Definition 8.60 and Exercises 8.61–62, p. 274](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294),
ask for the homomorphism associated to a quasi-action and an example
on the real line with full kernel. We take integer translations.

## How can different translations become equal?

Every integer $n$ gives a map $p_n(x)=n+x$ on the real line.
At **each** point, all the images under distinct translations are
distinct. Yet each translation represents the identity in the
[quasi-isometry group](QuasiIsometry.md#when-do-maps-have-the-same-effect).
Indeed its distance from the identity is $|n|$ everywhere.

This is a geometric action. Translations preserve distances and satisfy
the group laws exactly. To check metric properness, fix $x$ and $R$.
Only the finitely many integers in $[-R,R]$ can move $x$ by at most
$R$ when $R$ is nonnegative. To check coboundedness, take the orbit
of zero. Every real number lies within one of its floor.

The two conclusions depend on the order of the quantifiers.
For each element of the kernel there is one bound working at every
point. A single bound for the entire kernel would fail even at zero.

## Why is there a homomorphism?

Let $G$ be any group with a left [quasi-action](QuasiAction.md)
$p$ on a metric space $X$. Each $p_g$ is a quasi-isometry.
Write $[p_g]$ for its class modulo finite distance. The identity and
product errors disappear in the quotient, giving
$$
[p_1]=[\mathrm{id}],\qquad [p_{gh}]=[p_g\circ p_h].
$$
Thus $g\mapsto[p_g]$ is a homomorphism to $QI(X)$. Its kernel consists of
exactly the elements for which $x\mapsto d(p_g x,x)$ is bounded.
The integer action above is faithful as a group of maps, while the
homomorphism to $QI(\mathbb R)$ has kernel $\mathbb Z$.

## Lean

[QuasiActionClass](../GGT/Metric/QuasiActionClass.lean) defines
`Metric.QuasiAction.toQI` and proves `Metric.QuasiAction.mem_ker_toQI`.
The category uses metric spaces. In diagrammatic order the arrow for
$h$ precedes the arrow for $g$ in the product $gh$.

[IntegerTranslations](../GGT/Examples/IntegerTranslations.lean)
uses `Multiplicative ℤ` to write the acting group multiplicatively.
Its `injective`, `proper`, `cobounded` and `full_kernel` theorems refer
to the same maps. The [tests](../GGTTest/Metric/QuasiActionClass.lean)
check the composition order for arbitrary groups and exhibit a kernel
element exceeding any proposed common displacement bound.
