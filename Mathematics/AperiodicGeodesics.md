# When does a shortest word repeat geodesically?

**Sources.** Aubrun and Bitar, [Proposition 37, pp. 23–24][prop] and
[Theorem 72, p. 39][thm], relate periodic walks to elements of infinite
order. We test the two conclusions of Proposition 37 separately, prove a
sufficient condition for self-avoidance and use [Osin, Corollary 1.2,
p. 2][osin] to examine the converse in Theorem 72. The key distortion
example already appears in [de Cornulier and Tessera, p. 463][ct].

[prop]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23
[thm]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=39
[osin]: https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p01-p.pdf#page=3
[ct]: https://msp.org/gt/2008/12-1/gt-v12-n1-p11-p.pdf#page=3

Take a finite symmetric generating set excluding the identity, as on
[pp. 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=7).
A signed letter in Lean records a generator or its inverse. Repeating a
nonempty word in both directions gives a point of the **skeleton** if
no vertex is repeated, and a point of the **geodesic skeleton** if every
finite segment is shortest. Every segment can be shifted by whole periods
into a finite repetition. Thus the first condition excludes nonempty
identity blocks in finite repetitions. The second says that all finite
repetitions are shortest, since every subpath of a shortest path is shortest.

## Two tests of Proposition 37

Fix an element $g$ of infinite order. Choose $k\ge1$ minimising
$|g^k|$ over positive powers, and a shortest word for $g^k$.
Proposition 37 asserts that repeating this word is self-avoiding and
geodesic. Both conclusions can fail, even with a unique minimiser.

* **A return at the join.** In $\mathbb Z\wr\mathbb Z$, let $t$ move
  one step and $a$ add one at the cursor. Take $g=tat^{-1}$. For $n>0$,
  $g^n$ needs $n$ adjustments at site one and two moves to visit it and
  return. Thus $|g^n|=n+2$, minimised at $k=1$. The word $tat^{-1}$
  is shortest. Two copies contain $t^{-1}t$, a return to the same
  vertex. See [singleTrip_power_length and singleTrip_not_selfAvoiding](../GGT/Examples/AperiodicGeodesics.lean).
* **A shortcut without a return.** On $\mathbb Z$ take steps
  $\pm1,\pm4,\pm5$ and $g=2$ in additive notation. The only positive
  multiple of $2$ of length one is $4$. Repeating this step gives distinct
  vertices, but five steps of size four cost more than four steps of size
  five. This is the first failure, since $4n>5(n-1)$ for $1\le n\le4$.
  [ShortPower](../GGT/Examples/ShortPower.lean) proves the minimum,
  self-avoidance and the first failure. The [executable tests](../GGTTest/Examples/ShortPower.lean)
  check both paths end at $20$. The step $5$ itself repeats geodesically.

In the first example the minimum controls $|g^k|$, whereas the distance
from $f$ to $g^k f$ measures $|f^{-1}g^k f|$. These can differ. In the
second example even a minimum over conjugates cannot force geodesicity.
The relevant condition is [full stable speed](StableLength.md), namely
$\tau(g^k)=|g^k|$. For a further example, in [BS(1,2)](BaumslagSolitar.md)
the base generator $a$ has infinite order and length one but is conjugate
to $a^2$. Hence $\tau(a)=2\tau(a)=0$. No representative of any positive
power of $a$ repeats geodesically. The one-letter word avoids itself.

## A sufficient condition for self-avoidance

[Aubrun and Bitar, *Domino Snake Problems on Groups*, Proposition 9](https://arxiv.org/pdf/2307.12655#page=17)
minimise over all infinite-order elements for existence. To keep a prescribed
element, compare [Krön and Möller, Claim 5, p. 12](https://doi.org/10.1007/s12188-008-0007-7).
In their setting of hyperbolic graph automorphisms they minimise displacement
over vertices and positive powers to obtain a double ray. For left translation
on a right Cayley graph this displacement is $d(v,g^i v)=|v^{-1}g^i v|$.

Minimise length over **all conjugates of all positive powers** of the
chosen infinite-order element. Let $w$ be a shortest word for the
minimiser and $L=|w|>0$. Suppose a block of length $j>0$ represents
the identity. Starting there, read $m=\lceil j/L\rceil$ whole periods.
This is a rotation of $w^m$, hence represents another conjugate of a
positive power. Removing its initial identity block leaves a word of
length $mL-j<L$, a contradiction.

Conversely, a self-avoiding period represents an element of infinite
order, since a positive power equal to the identity would close a walk.
This proves the characterization for the ordinary skeleton in
[Theorem 38, p. 24][prop]. See [PeriodicWalk](../GGT/Presentation/PeriodicWalk.lean),
in particular `exists_selfAvoidingPeriod_iff`.

## A group with no periodic geodesic

[De Cornulier and Tessera, p. 463][ct] already observe that in Osin's example
each element is conjugate to its square. Repeated doubling gives at most
logarithmic growth of the lengths of its powers, excluding even an undistorted
infinite cyclic subgroup. For the periodic-point question it suffices to
show that stable length vanishes.

Every group with finitely many conjugacy classes has zero stable length
on every element. Indeed for any $g$ there are distinct $i,j\ge0$ with
$g^i$ conjugate to $g^j$, so $i\tau(g)=j\tau(g)$. A geodesic period
would have positive speed equal to its length.

[Osin's embedding theorem][osin] applied to $\mathbb Z$ supplies a
two-generated torsion-free group with exactly two conjugacy classes and
an element of infinite order. For every finite symmetric generating set,
its ordinary skeleton has a periodic point and its geodesic skeleton
has none. This contradicts the implication from aperiodicity of the
geodesic skeleton to torsion in [Theorem 72][thm] and
[Theorem E, p. 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=5).
The implication from torsion to aperiodicity holds for both skeletons.

Lean proves the implication below for any generating family.
The existence of Osin's group is external. The
[tests](../GGTTest/Examples/AperiodicGeodesics.lean) also check the
lamp and Baumslag–Solitar examples.

```lean
import GGT.Examples.AperiodicGeodesics

example {G ι : Type*} [Group G] [Finite (ConjClasses G)] (P : Group.Generators G ι)
    (g : G) (hg : ¬ IsOfFinOrder g) :
    (∃ w, P.IsSelfAvoidingPeriod w) ∧ ¬ ∃ w, w ≠ [] ∧ ∀ k, P.HasLocalPowers k w :=
  P.periodic_selfAvoiding_without_periodic_geodesic ⟨g, hg⟩
```
