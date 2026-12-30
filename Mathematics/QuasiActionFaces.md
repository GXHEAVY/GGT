# Can faces detect a quasi-action?

**Sources.** [Druţu and Kapovich, Definition 8.58 and Example 8.59](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293)
give the uniform laws of a quasi-action and the defect test for
translations. Compare their [Lemma 9.28](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=318)
on images of faces. [Cencelj, Dydak, Vavpetič and Virk, Definitions 4.8–4.9 and Example 4.10](https://arxiv.org/pdf/0906.1372#page=11)
compare close maps by contiguity at a later stage of a coarse complex.
Here we ask for a single affine rule for changing the scale in all
the group laws.

Let $G$ be a group. Assign to each $g$ a map $p_g:X\to X$ of
a pseudometric space. Write $p_g(s)$ for the image of a set
$s$. A [Rips face at scale $r$](RipsComplex.md) is a nonempty
finite set with all distances at most $r$.

**These maps form a [quasi-action](QuasiAction.md) if and only
if there are constants $a\ge 1$ and $b\ge 0$ such that the
following two sets are faces at scale $ar+b$ for every scale
$r\ge 0$, every $r$-face $s$ and every $g,h\in G$.**

$$
s\cup p_1(s),\qquad
p_{gh}(s)\cup p_g(p_h(s)).
$$

The maps need not give an exact action even on vertices. The same
constants must work for all products.

## Recovering the laws from points and pairs

Test the singleton $\{x\}$ at scale zero. The first union says
$p_1$ moves $x$ by at most $b$. The second says the two ways of
acting by a product disagree by at most $b$ at $x$.

Now take $s=\{x,y\}$ with $r=d(x,y)$ and use the product $g\cdot 1$.
The union contains $p_g(x)$ and $p_g(y)$ because $g\cdot 1=g$.
Their distance is at most $ar+b$. This argument never replaces
$p_1$ by the identity map. These three bounds are exactly the
[conditions used in Lean](QuasiAction.md#one-bound-for-all-products).
They also give the lower distance estimate and coarse density by
using the inverse element.

## One enlarged scale works

In the other direction suppose every $p_g$ takes $r$-faces to
$(ar+b_0)$-faces with $a\ge 1$. Write $c$ for the uniform product
error and $u$ for the identity displacement. Each point of the
product union is within $c$ of a point of $p_{gh}(s)$. The
triangle inequality bounds the diameter by $ar+b_0+2c$.
The identity union has diameter at most $r+2u$. Thus
$b=\max(2u,b_0+2c)$ works. We pay for two moved endpoints because
the composite may have larger diameter than the direct image.

## A separate bound for each element

For a quasi-action on a metric space, a group element belongs to the
[kernel of the map to the quasi-isometry group](QuasiActionClass.md)
exactly when some $b_g$ works for that element at every scale.
The test is that $s\cup p_g(s)$ is an $(r+b_g)$-face for every
$r$-face $s$. Singletons recover [finite distance](QuasiIsometry.md#when-do-maps-have-the-same-effect)
from the identity. In the other direction twice a displacement
bound suffices.

## Real translations and quasimorphisms

Let $\varphi:G\to\mathbb R$ be any function. For
$p_g(x)=\varphi(g)+x$, the maps are isometries. The product
error is independent of $x$. Example 8.59 says that this family
is a quasi-action exactly when there is a common bound on

$$
|\varphi(gh)-\varphi(g)-\varphi(h)|.
$$

Indeed, setting $g=h=1$ also bounds $|\varphi(1)|$. Thus
$\varphi$ is a [quasimorphism in the sense of Definition 5.119](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=187)
when the family is a quasi-action. Even the constant function
$\varphi=1$ works, though the identity moves every point.

Consider the integer group acting on the real line by translation.
Each element belongs to the kernel. Now change the family to
$p_n(x)=x+n^2$. Each map is still an isometry at finite distance
from the identity, and for each fixed pair $m,n$ the two product
maps are at finite distance. But the error is $|2mn|$. Even
setting $n=1$ gives no bound independent of $m$. The new family
fails the face test already on singletons.

## Lean declarations

In [Metric.QuasiActionFaces](../GGT/Metric/QuasiActionFaces.lean)
use `Metric.quasiAction_iff_rips_union` for the uniform test,
`Metric.finiteDistance_id_iff_rips_union` for one map, and
`Metric.QuasiAction.mem_ker_iff_rips_union` for a kernel element.
Use `Metric.quasiAction_translation_iff` for the real defect criterion.
Finite images and unions use decidable equality on the space.
A classical instance suffices.

The [tests](../GGTTest/Metric/QuasiActionFaces.lean) prove the face
condition for rounded translations on the integers, the individual
bounds for ordinary translations on the real line and failure of
the uniform condition for squared translations. They also check
the constant function with value one for any group.
