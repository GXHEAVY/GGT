# Can an action almost fix a unit vector?

[Valette, Theorem 2.3](https://users.fuw.edu.pl/~psoltan/pdf/Affine%20isometric%20actions%20on%20Hilbert%20spaces%20and%20amenability.pdf#page=6)
gives the L² criterion for the left regular representation of a locally compact group.
We prove a discrete ℓ² version with finite support for actions on arbitrary sets using
the [Følner criterion and Tarski alternative](Foelner.md).

## The test

Let a group $G$ act on a set $X$. Given any finite $K\subseteq G$ and any
$\varepsilon>0$, can we find a finitely supported function $f:X\to\mathbb R$ with

$$
\sum_x f(x)^2=1,\qquad
\sum_x (f(g^{-1}x)-f(x))^2<\varepsilon^2\quad(g\in K)?
$$

By [`MulAction.amenable_iff_reiterTwo`](../GGT/Amenability/Reiter.lean)
the answer is yes exactly when there is a $G$-invariant finitely additive
probability on all subsets of $X$. The sums make sense even for uncountable
$X$ because only finitely many terms are nonzero.

## From small boundaries to vectors

Take the indicator of a finite nonempty Følner set $S$, divided by
$\sqrt{|S|}$. Its squared displacement under $g$ is
$|gS\mathbin{\triangle}S|/|S|$. For every $g\in K$ the numerator is at most
twice the size of the external boundary $KS\setminus S$. Thus a single
sufficiently small boundary works for all the requested translations.

For example, take $N$ consecutive integers and translate by one step.
The two endpoints contributing to the symmetric difference give squared
displacement $2/N$. In the [integer and free group tests](../GGTTest/Amenability/Reiter.lean)
the criterion holds for the action by integer translations and fails for the
rank-two free group acting on itself.

## Why two copies prevent almost invariance

If the Følner condition fails, the [matching argument](../GGT/Amenability/Paradoxical.lean)
gives a bijection $e$ from two copies of $X$ onto $X$. Each point $x$ of
either copy goes to some $gx$ with $g$ chosen from one finite set $K$.

For a finitely supported unit vector, apply
$2a^2\le 3b^2+6(b-a)^2$ with $a=f(x)$ and $b=f(e(p))$, where $p$ is the
chosen copy of $x$. The difference between right and left is $(2a-3b)^2$.
Sum over both copies of the support. The left side gives four and the first
term on the right gives at most three by injectivity. Bound each displacement
by the sum over all available moves. The result is

$$
1\le 12\sum_{g\in K}\sum_x (f(gx)-f(x))^2.
$$

Testing the inverses of the moves with squared tolerance
$1/(12(|K|+1))$ contradicts this bound. This proves existence of Følner
sets without a procedure to extract a particular set from a vector.
