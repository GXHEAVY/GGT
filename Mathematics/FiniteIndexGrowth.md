# How much does a finite-index lattice tell us about growth?

**Sources.** Clara Löh, *Geometric Group Theory*,
[Corollary 4.4.5](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=116)
relates a group and a finite-index subgroup by quasi-isometry.
[Corollary 5.2.6 and Example 5.2.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=140)
give the growth consequences and the lattice case. We prove the finite-index
comparison directly by tracking the length in the proof of
[Schreier's lemma](https://planetmath.org/schreierslemma).

## The theorem

Suppose a group $G$ has a finite generating family $P$ and a subgroup of finite
index isomorphic to $\mathbb Z^d$. Write $v_P(r)$ for the number of elements
represented by at most $r$ letters from $P$ and their inverses, including the
identity. There are positive integers $a,b$ such that, for every integer $r\ge 1$,

$$
\frac{1}{a}r^d \le v_P(r) \le b r^d.
$$

The constants may depend on the generators. The degree is always $d$. In Lean
the lower inequality reads $r^d\le a\,v_P(r)$, so no rounding occurs.
The polynomial upper bound also gives [amenability](Amenability.md).

The degree-specific theorem takes the lattice subgroup or its embedding as input.
It does not require normality.

**What if we only know that a finite-index subgroup is abelian?** Following
[Löh, Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141),
we can obtain a lattice from the structure theorem. Schreier's lemma gives finite
generation of the subgroup. Mathlib then splits it as $\mathbb Z^d\times T$ for
some $d$ and some finite group $T$. The free factor has index $|T|$ in that
subgroup, so its index in $G$ is finite too. Lean proves existence of a degree
and amenability from this weaker input. The proof does not compute the rank
from a presentation.

## Count one particularly convenient ball

On $\mathbb Z^d$ allow any simultaneous change of the coordinates by $-1$, $0$
or $1$. In two dimensions these are the eight neighbouring squares and a
stationary move. The stationary move cannot shorten a word.

After $r$ steps each coordinate lies in $[-r,r]$. Conversely, starting at a
point of that cube, move every nonzero coordinate one unit towards zero.
After at most $r$ moves we are at the origin. Reversing the moves reaches the
point, so the ball is exactly the cube. Its cardinality is $(2r+1)^d$.
For $r\ge 1$ this lies between $r^d$ and $3^d r^d$. The formula also covers
$d=0$, when there is just one point.

## Account for each coset

Let $H$ have finite index $m$ in $G$. Pick one representative of each right
coset $Ht$, choosing $1$ for $H$. Suppose a prefix of a word evaluates to
$ht$ with $h\in H$. For the next signed letter $s$, let $u$ represent $Hts$.
Then

$$
(ht)s=h\,(tsu^{-1})\,u.
$$

The correction $tsu^{-1}$ belongs to $H$. There are finitely many such
corrections. They generate $H$ because a word ending in $H$ has final
representative $1$. Each original letter contributes at most one correction.

For example, take the even integers inside the integers and representatives
$0,1$. Three successive unit steps produce corrections $0,2,0$ and leave
representative $1$. Their sum with the representative is $3$. The
[even-integer test](../GGTTest/Growth/EvenIntegers.lean) checks the transversal
and instantiates the counting bound with index two.

Now give $H$ any finite generating family $Q$. Expressing the corrections in
$Q$ costs at most $B$ letters each for a fixed positive integer $B$. Thus each
element of the ambient ball is determined by a subgroup element of length at
most $Br$ and one of $m$ representatives. In the other direction each letter
of $Q$ costs at most some $A$ letters in $P$. We have proved

$$
v_Q(r)\le v_P(Ar),\qquad v_P(r)\le m\,v_Q(Br).
$$

These estimates work for any finite-index subgroup. They preserve both
subexponential growth and polynomial growth of a specified degree in either
direction.

## Why the lower bound holds at every positive radius

Take $Q$ to be the cube steps on our lattice. The upper bound follows by
substituting the cube count. For $r\ge A$, put $n=\lfloor r/A\rfloor$.
Then $n\ge 1$, $An\le r$ and $r\le 2An$. Hence

$$
r^d\le (2A)^d n^d\le (2A)^d v_Q(n)\le (2A)^d v_P(r).
$$

For $1\le r<A$ the same bound follows from the identity element alone.
This last step keeps the statement valid even when a lattice generator
requires a long word in $G$.

## Using the result

Import `GGT.Growth.VirtuallyAbelian` for the growth theorem. The
[wallpaper group example](WallpaperP4.md) uses the embedding form and
[applies it in Lean](../GGT/Examples/WallpaperP4.lean).

| Input or question | Lean declaration |
| --- | --- |
| Rewriting with a final representative | [`Group.Generators.exists_schreier_factor`](../GGT/Growth/Schreier.lean) |
| Upper bound with the index factor | [`Group.Generators.wordGrowth_le_of_finiteIndex`](../GGT/Growth/FiniteIndex.lean) |
| Subexponential growth in either direction | [`Group.Generators.subexponential_iff_of_finiteIndex`](../GGT/Growth/FiniteIndex.lean) |
| Transfer of polynomial degree | [`Group.Generators.polynomialGrowth_iff_of_finiteIndex`](../GGT/Growth/Polynomial.lean) |
| Exact count for cube steps | [`IntLattice.cube_wordGrowth`](../GGT/Growth/Lattice.lean) |
| Injective homomorphism with finite-index image | [`Group.Generators.polynomialGrowth_of_finiteIndex_lattice`](../GGT/Growth/VirtuallyAbelian.lean) |
| Subgroup and isomorphism | [`Group.Generators.polynomialGrowth_of_lattice_subgroup`](../GGT/Growth/VirtuallyAbelian.lean) |
| Finite-index abelian subgroup | [`Group.Generators.exists_polynomialGrowth_of_abelian_subgroup`](../GGT/Growth/AbelianSubgroup.lean) |
| Invariant finitely additive probability | [`Group.Generators.amenable_of_finiteIndex_lattice`](../GGT/Amenability/VirtuallyAbelian.lean) |
| Amenability without a chosen lattice | [`Group.Generators.amenable_of_abelian_subgroup`](../GGT/Amenability/VirtuallyAbelian.lean) |
