# How many walls separate two vertices?

[Cashen, Definition 1.3.37 through Corollary 1.3.39](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=191)
gives the wall count for median graphs.
[Dyer, equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion set and its product rule for Coxeter groups.
We use a criterion on a given family of cuts and apply it both to tree
edges and to Coxeter reflections. No median hypothesis enters the criterion.

For Coxeter systems, see the [inversion-set formula](#coxeter-walls),
[integrality of stable length](#what-happens-on-taking-powers),
[finite straightness test](#how-many-powers-test-straightness),
[two-power speed formula](#can-two-powers-give-the-exact-speed) and
[right-angled evaluator](#right-angled-systems).

## A test on edges

Let $D$ be a connected simple graph. For each label choose a set of
vertices as its positive side. Write $W(x)$ for the labels whose positive
side contains $x$. The labels separating $x$ and $z$ form the symmetric
difference $W(x)\triangle W(z)$.

[SimpleGraph.IsWallMap](../GGT/Metric/Walls.lean) asks for two properties
of every oriented edge from $x$ to $y$.

1. Exactly one label changes.
2. For **every** $z$ with $d(y,z)<d(x,z)$, that label separates $x$ from $z$.

These conditions are necessary and sufficient for

$$
d(x,z)=|W(x)\triangle W(z)|
$$

for all pairs, with finitely many separating labels. The set of all
labels and the individual $W(x)$ can be infinite.

Indeed, take the first step of a shortest walk to $z$. Its label
disappears from the separating set and all other labels keep their status.
Induct on the remaining length, starting with the empty difference at $z$.
Conversely, the formula makes each edge change one label. If that label
did not separate $x$ from $z$, crossing it would increase the count by one.

A vertex $y$ lies on a shortest walk from $x$ to $z$ exactly when the
two legs have disjoint sets of separating labels. Any common label
contributes twice to the sum of the two distances and cancels from the
symmetric difference. In particular, if $W(x)$ is empty, the test is
$W(y)\subseteq W(z)$.

Applying the test to three intervals gives the [majority criterion](Medians.md#what-can-the-walls-tell-us).
The six-cycle shows why an exact wall count alone cannot guarantee a median.

## Tree edges

Choose a root and orient each edge away from it. Its positive side consists
of vertices closer to its far endpoint. Only [that edge](../GGT/Tree/EdgeSide.lean)
crosses the cut. Walking along it towards a vertex puts us on that vertex's
side, so both conditions hold.

[The tree formula](../GGT/Tree/Walls.lean) works for infinite trees even
with infinite degrees. On the integer line the vertices $-2$ and $3$ are
separated by five edges for [every choice of root](../GGTTest/Tree/Walls.lean).

## Coxeter walls

For the application to common prefixes see [right weak meets](CoxeterMedians.md).

Take a Coxeter system with simple reflections $S$, and write $\ell$ for
[Coxeter length](CoxeterLength.md). Use **right** steps $w\mapsto ws$
in the Cayley graph. The coordinates are **left** inversions

$$
N(w)=\{t\mid t\text{ is a reflection and }\ell(tw)<\ell(w)\}.
$$

Here a reflection is any conjugate of a simple reflection.
We prove the product formula

$$
N(xy)=N(x)\triangle xN(y)x^{-1}.
$$

The [parity argument](../GGT/Coxeter/WallParity.lean) starts by assigning
to each simple reflection $s$ the operation
$A\mapsto\{s\}\triangle sAs^{-1}$ on sets of group elements.
For a word $s_1\cdots s_k$, the resulting operation conjugates by the
product and toggles each label

$$
(s_1\cdots s_{j-1})s_j(s_1\cdots s_{j-1})^{-1}
$$

once per occurrence. This is
[Mathlib's left inversion sequence](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/GroupTheory/Coxeter/Inversion.lean).
For each relation $(su)^m=1$, the sequence has two identical halves.
The labels cancel in pairs. Thus the operations define an action, even
before identifying the labels with inversions.

Apply the operation for $w$ to the empty set and call the result $P(w)$.
Composition gives the product formula for $P$. In a reduced word no
label repeats, and Mathlib proves that each listed label is a left
inversion. Hence $P(w)\subseteq N(w)$ and $|P(w)|=\ell(w)$.

Why does this find **all** inversions? A reflection $t=usu^{-1}$ changes
its own coordinate when taking $u$ to $tu=us$. By the product formula,
conjugation by $t$ fixes the label $t$, so $t\in P(t)$ and the same
coordinate changes for every pair $w,tw$. If $t\in N(w)$ were missing
from $P(w)$, it would occur in $P(tw)$. This would imply
$\ell(w)<\ell(tw)$, a contradiction.

This proof also gives strong exchange. An inversion occurs an odd number
of times in the list for **any** expression. Multiplying by that reflection
on the left deletes the letter at an occurrence. Compare
[Lim's Lean treatment](https://github.com/mlyean/lean-coxeter/blob/master/Coxeter/StrongExchange.lean).

## From the identity to any pair

Set $y=x^{-1}z$ in the product formula. The separating labels of $x,z$
are conjugate to the inversions of $x^{-1}z$. Their number is therefore
$\ell(x^{-1}z)$, precisely the [right Cayley distance](../GGT/Coxeter/Walls.lean).
There is no finiteness assumption on $S$.

For type $A_2$ the two reduced words $sts$ and $tst$ meet the same
three labels in opposite orders. The [tests](../GGTTest/Coxeter/Walls.lean)
check equality of their sets, the explicit set $\{s,sts,t\}$ and its
cardinality. These vertices are group elements. The
[root translation graph](RootGraphs.md) uses different steps.

## What happens on taking powers?

[Cornulier, Corollaries 6.A.2 and 6.A.4, pp. 42–43](https://www.normalesup.org/~cornulier/fw.pdf#page=42)
gives an integral slope with bounded nonnegative error for cardinal
definite functions on $\mathbb Z$, and an application to distortion.
Our [wall argument](../GGT/Metric/WallSpeed.lean) starts with a permutation
$\sigma$ of a set of labels and a finite subset $A$. At time zero no labels
are marked. Each step permutes the labels and toggles those in $A$.

$$
S_0=\varnothing,\qquad S_{n+1}=A\triangle\sigma S_n.
$$

[For Coxeter groups](../GGT/Coxeter/StableLength.lean) take $A=N(w)$ and
$\sigma(t)=wtw^{-1}$. Dyer's formula gives $S_n=N(w^n)$.
For **every** Coxeter system and element $w$, the theorem
`CoxeterSystem.length_pow_growth` gives natural numbers $k,C,N,b$ and a
periodic function $r:\mathbb N\to\mathbb N$ with $r(0)=0$ such that

$$
nk\leq\ell(w^n)\leq nk+C\quad(n\geq 0),\qquad
\ell(w^n)=nk+b+r(n)\quad(n\geq N).
$$

In particular $k$ is the [stable word length](../GGT/Growth/StableWordLength.lean),
the limit of $\ell(w^n)/n$. We count **simple** generators throughout.
Allowing arbitrary reflections as generators gives a different length.

### Where the two parts of the error come from

Split off the finite orbits meeting $A$. Their union is finite and the
update on its subsets is a bijection, so the corresponding count $r$ is
periodic from the start.

For the remaining labels, write $U$ for the part of $A$ left over and
$T_n$ for the corresponding marked set. A given label in $U$ can visit
any other given label in $U$ at most once. Finiteness of $U$ now gives
a time after which $U$ and $\sigma^n U$ are disjoint. The two recursions

$$
T_{n+1}=U\triangle\sigma T_n=T_n\triangle\sigma^n U
$$

then show that $U\cap\sigma T_n$ stops changing. Consequently the increment

$$
|T_{n+1}|-|T_n|=|U|-2|U\cap\sigma T_n|
$$

is eventually a constant $k$. It cannot be negative since the counts
stay nonnegative. Once this holds from time $N$ onwards,
$|T_{N+n}|=|T_N|+nk$. The identity
$T_{N+n}=T_N\triangle\sigma^N T_n$ gives
$nk\leq |T_n|\leq nk+2|T_N|$ at **all** times. In particular
$b=|T_N|-Nk$ is nonnegative.

### Can the speed vanish?

Exactly for finite-order elements, by
[`stableWordLength_eq_zero_iff_isOfFinOrder`](../GGT/Coxeter/StableLength.lean).
Zero speed gives a uniform bound on the lengths of powers. With
infinitely many generators a ball need not be finite. Instead fix one
word for $w$ and concatenate copies of it. Strong exchange gives a reduced
subword for each product, so the reduced words use just the finitely many
letters of that first word. Bounded length now leaves finitely many
possibilities and $w$ has finite order. The converse follows from
periodicity. Thus $\ell(w^n)\geq n$ for every infinite-order element.

### Two examples

* For two simple reflections $s,t$ with product of order $m$, the
  [dihedral calculation](../GGT/Coxeter/StableDihedral.lean) gives
  $\ell((st)^n)=2n$ precisely when $2n\leq m$ or $st$ has infinite order.
  The alternating word has distinct inversion labels exactly up to this
  cutoff. In rank two the order equals the matrix entry, with zero
  encoding infinity. A map to the dihedral group witnesses the full order.
  For $m=2a+2$ the first failure is at $a+2$, arbitrarily late with
  both the rank and the initial length fixed at two.
* Adjoin a commuting simple reflection $u$ to the infinite dihedral
  system, giving a rank-three system. For $w=stu$, the even powers
  satisfy $w^{2n}=(st)^{2n}$, of length $4n$. Hence $\ell(w^n)\geq 2n$.
  For odd $n$, multiplying $(st)^n$ by $u$ changes its length by one,
  forcing $\ell(w^n)=2n+1$. The speed is two and the error oscillates.

The [Lean tests](../GGTTest/Coxeter/StableLength.lean) prove both families
symbolically. They do not compute onset times for arbitrary input.

## How many powers test straightness?

[Marquis, p. 3](https://arxiv.org/pdf/1310.1021#page=3)
calls $w$ **straight** when $\ell(w^n)=n\ell(w)$ for every natural number $n$.
This is equivalent to stable length $\ell(w)$.
Marquis gives a criterion involving conjugacy and torsion.
In finite rank, existence of a uniform test also follows from an automaton
for all reduced words, as in [Parkinson and Yau, Theorem 1.25](https://arxiv.org/pdf/2107.09962#page=12).
If $N$ copies are accepted with $N$ states, two of the $N+1$ block boundaries
have the same state. Repeating that loop gives arbitrarily long accepted
powers, and every prefix of a reduced word is reduced. The following
exponent comes directly from the Coxeter matrix.

For finite rank $d$, choose any prime $p$ such that $2m$ divides $p-1$
for every **finite off-diagonal** matrix entry $m$.
In Lean an entry of zero means infinity and imposes no condition.
Put $K=p^d+1$. The theorem
[`isStraight_iff_of_wallPrime`](../GGT/Coxeter/WallCutoff.lean) says

$$
w\text{ is straight}\quad\Longleftrightarrow\quad\ell(w^K)=K\ell(w).
$$

[Prime search](../GGT/Coxeter/WallPrime.lean) takes the first eligible
prime. There is always one by
[Mathlib's theorem on primes congruent to one](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/NumberTheory/PrimesCongruentOne.lean#L27-L31)
applied to a common multiple of the required $2m$.
The resulting exponent can be very large. In type $A_2$ it is $50$,
although the word $st$ already fails at its square.

### A chain at the first failure

[Parkinson and Yau, Definition 7.1](https://arxiv.org/pdf/2107.09962#page=41)
call a positive root super-elementary if it occurs as the sole common
inversion of two elements. We index the positive roots by reflections,
so our condition is $N(x)\cap N(y)=\{t\}$ for some $x,y$.
Their Proposition 7.2 compares these roots with elementary roots.
Our argument counts only the reflections arising together at one failure.

Suppose $w^{q+1}$ is the first failed power. Each shorter power has full
length, and failure at $q+1$ means $N(w)$ intersects $N(w^{-q})$.
Follow a shortest path from $1$ to $w$, stopping at the first vertex
$u$ whose inversion set meets $N(w^{-q})$. The intersection consists
of one label $t$, since each step adds just one. Then
[`first_failure_chain`](../GGT/Coxeter/Straight.lean) produces the $q$
distinct super-elementary reflections

$$
t_j=w^jtw^{-j}\in N(w^q),\qquad 0\leq j<q.
$$

Indeed, translate the paths to $u$ and $w^{-q}$ by $w^j$.
Their translated endpoints satisfy
$N(w^ju)\cap N(w^{-(q-j)})=\{t_j\}$.
To see why no other label enters the intersection, apply the product
formula to both endpoints. The set $N(w^j)$ is disjoint from
$w^jN(u)w^{-j}$ since $w^{j+1}$ has full length. It is also disjoint
from $N(w^{-(q-j)})$ since $w^q$ has full length. The only common
label left is therefore the translate of $t$. Moreover $t_j$ enters
the nested sequence of inversion sets exactly between $w^j$ and
$w^{j+1}$, giving distinctness.

### Coloring crossing walls

Two walls **cross** if all four membership patterns occur among the
$N(x)$. Distinct super-elementary inversions of $w^q$ cross. The identity
and $w^q$ give neither and both. Each singleton intersection defining
super-elementarity supplies a witness to one wall without the other.

Compare [Dranishnikov and Schroeder, p. 320](https://ems.press/content/serial-article-files/29477?nt=1#page=10)
on partitions of walls into families associated to trees. Our
[coloring criterion](../GGT/Coxeter/WallColors.lean) uses a homomorphism
$f:W\to H$ to any group. Require $f(s)f(u)$ to have **exact** order $m$
whenever the defining exponent of $su$ is finite. Color a wall $t$ by
$f(t)$. Crossing walls must have distinct colors.

For the proof, suppose distinct walls $t,u$ have the same color. Record
the transposition $(01)$ whenever a path crosses $t$, and $(12)$ when
it crosses $u$. Multiply the recorded permutations in order.
The first half of any translated defining relation $(s_i s_j)^m$ has
distinct colors by the order assumption. The second half repeats
the same walls. At most one of $t,u$ occurs per half, so the recorded
product is trivial around the relation. The lift from the presentation
now makes the product depend only on the path endpoints.

If these walls crossed, we could travel from neither to both through
either of the two intermediate sectors, using shortest paths on each
leg. The two possible products would be $(01)(12)$ and $(12)(01)$.
They differ, a contradiction.

This gives smaller tests when a convenient representation is available.
It suffices to test the power $k+1$ if for each $t\in N(w)$ the color
$f(t)$ returns under conjugation by $f(w)$ at some positive time at most
$k$. In particular one can use the order of $f(w)$ if finite. Otherwise
the criterion still applies whenever the individual returns are bounded.
A first failure later than $k+1$ would repeat a color in the chain.

### From the matrix to finitely many colors

[Marberg, Lecture 7, pp. 3–4](https://www.math.hkust.edu.hk/~emarberg/teaching/2017/Math6150F/lectures/07_Math6150F_Spring2017.pdf#page=3)
analyses the real geometric representation on pairs of generators.
Our [field construction](../GGT/Coxeter/WallRepresentation.lean) uses
dual coordinates over $\mathbb F_p$. Take a symmetric matrix $A$ with
diagonal entries $2$. For each finite off-diagonal exponent $m$ set
$A_{ij}=-(z+z^{-1})$ for a primitive $2m$-th root of unity $z$.
For infinite exponents the corresponding coefficients can be arbitrary,
subject to symmetry. Write $A_i$ for row $i$. Use the self-inverse maps

$$
s_i(x)=x-x_i A_i.
$$

The representation need not be faithful. For instance, $p=2$ is
allowed precisely when there are no finite off-diagonal exponents.
Our construction then takes the zero matrix, so every generator acts
as the identity.

For the pair $i,j$ of finite off-diagonal exponent $m$, the forms $x_i+zx_j$ and
$x_i+z^{-1}x_j$ acquire factors $z^2$ and $z^{-2}$ under $s_i s_j$.
They are independent and their factors have order $m$.
After $m$ steps the two coordinates are restored. All changes lie in
the span of $A_i,A_j$, where the two coordinates determine the vector
because $4-A_{ij}^2=-(z-z^{-1})^2\ne0$. Hence $s_i s_j$ has exact
order $m$ on the whole space.

Finally [one vector determines a color](../GGT/Coxeter/WallVectors.lean).
Every conjugate of a simple reflection has the form

$$
x\longmapsto x-(v\cdot x)\,vA.
$$

For $s_i$ take $v=e_i$. Conjugating by $s_j$ replaces $v$ by
$v-(v\cdot A_j)e_j$. Thus there are at most $p^d$ colors. This bounds
the chain length $q$ and proves the cutoff.

### What runs

[`straightWordTest`](../GGT/Coxeter/WallCutoff.lean) accepts a word
exactly when it is reduced and its product is straight. It checks for
repeated labels in the inversion sequence of $K$ copies. It requires
decidable equality in the given group. A nonreduced word for the
identity fails this word test even though its product is straight.

The [cutoff tests](../GGTTest/Coxeter/WallCutoff.lean) run prime search
for $A_1,A_2,A_3,I_2(6)$ and evaluate the $A_2$ cutoff. In Mathlib
`CoxeterMatrix.I 4` has exponent $4+2=6$. The tests prove the answers for rank-two
systems symbolically and run the Boolean test on the infinite dihedral
model below. No implementation of the word problem for arbitrary Coxeter
presentations is assumed by the mathematical cutoff theorem or supplied
by the Boolean test.

## Can two powers give the exact speed?

[Januszkiewicz, Lemmas 1–3](https://www.impan.pl/shop/publication/transaction/download/product/88898#page=3)
uses orbits of mirrors for a normal torsion-free subgroup to embed
chambers in a product of trees. We work directly with the colors above.
One color at a time, noncrossing gives the four-point inequality of a
tree. No tree construction or torsion-free kernel is required.

Let $f:W\to H$ realise the prescribed finite exponents, and let
$L_c(x)$ count the inversions $t$ of $x$ satisfying $f(t)=c$.
Suppose $d>0$ and $f(w)^d$ commutes with every element of $f(W)$.
For finite $H$ one choice is the order of $f(w)$. Then our
[two-power formula](../GGT/Coxeter/StableColors.lean) is

$$
d\,\tau(w)=\sum_c \max\{0,L_c(w^{2d})-L_c(w^d)\},
$$

where $\tau$ denotes stable word length. The sum needs only the colors
of inversions of $w^d$, even for infinite $H$. Indeed the conjugation
step in the cocycle preserves colors for powers of $x=w^d$.

### Why the positive part appears

For a fixed color write $a_n=L_c(x^n)$. The distance counting that color
between $x^n$ and $x^{n+j}$ is $a_j$.
For any three sets $X,Y,Z$ of inversions of that color at three vertices,
either $X\cap Y\subseteq Z$ or $Y\cap Z\subseteq X$. Otherwise the
two witnesses to failure would cross, with the identity giving the
fourth sector. Counting gives

$$
|Y|+|X\triangle Z|\leq
\max\{|X|+|Y\triangle Z|,\,|Z|+|X\triangle Y|\}.
$$

Apply this to the last three vertices of $1,x^n,x^{n+1},x^{n+2}$ in
both relevant orders. Among

$$
a_n+a_1,\qquad a_{n+1}+a_2,\qquad a_{n+2}+a_1,
$$

neither of the last two quantities can be strictly larger than both
others. If $a_2\leq a_1$, induction bounds every $a_n$ by $a_1$.
If $a_2>a_1$, the middle term exceeds the first and must equal the last,
giving $a_{n+1}=a_1+n(a_2-a_1)$ by induction. Thus the slope in that
color is the positive part of $a_2-a_1$. Summing the slopes proves
the formula, with the total error at most $\ell(x)$ on powers of $x$.

### Evaluating a word

[`speedFromWalls`](../GGT/Coxeter/StableEvaluator.lean) takes the
generators, the color map, the exponent $d$ and a list of letters.
It reads each repeated word from the right, maintaining a finite
inversion set by conjugation and toggling. It sums only over colors
present at $2d$, since missing colors contribute zero.
Division by $d$ is exact by integrality of stable length.

The correctness theorem `PreservesFiniteExponents.speedFromWalls_eq`
requires the stated conditions on $f,d$ and decidable equality on both
groups. It applies to nonreduced input. The evaluator does not search
for a homomorphism or check these conditions.

[The infinite dihedral model](../GGT/Coxeter/StableLine.lean) verifies
a Coxeter system for Mathlib's `DihedralGroup 0`. All off-diagonal
exponents are infinite, so we can use one color and $d=1$.
[Executable tests](../GGTTest/Coxeter/StableEvaluator.lean) check seven
words, including $sts$ of speed zero, $(ts)^2$ of speed four and
$ssst$ of speed two.

### Right-angled systems

For a geometric derivation in finite rank, use one color per generator in
[Dranishnikov and Schroeder, proof of Theorem 1.1](https://arxiv.org/pdf/math/0402398#page=9).
The distance in each tree counts letters of that color.
By [Culler and Morgan, §1.3(iii)](https://marc-culler.info/static/home/papers/RTrees.pdf#page=6),
displacement is translation length plus twice the distance to the
characteristic set. Squaring preserves a translation axis and can enlarge
a fixed set. Thus in each tree the positive part of the displacement
increment on squaring equals the speed. The Lean proof uses wall counts.

In a right-angled system each off-diagonal exponent is $2$ or infinity.
[Green's normal form theorem via Ferov, Theorem 3.1](https://arxiv.org/pdf/1409.8594#page=8)
relates reduced expressions by interchanging commuting syllables.
We use the map recording the parity of each letter. The images of
different generators are different commuting involutions, so this map
realises every finite exponent and $d=1$ works for every element.

Conjugation leaves these colors unchanged. In a reduced expression
each inversion therefore has the color of the letter producing it.
If $l,k$ are **any** reduced expressions for $w,w^2$, the theorem
[`stableWordLength_eq_squareCount`](../GGT/Coxeter/StableCounts.lean)
says

$$
\tau(w)=\sum_{i\in\operatorname{supp}(l)}
\max\{0,\#_i(k)-\#_i(l)\}.
$$

Here $\#_i$ counts occurrences of $i$. No cyclic or finite-rank hypothesis
is required. For example in the commuting-flip system above, $l=stu$
and $k=stst$. The counts change by $1,1,-1$, giving speed two.
Taking the positive part only **after** summing would give one.

For arbitrary input the [right-angled evaluator](../GGT/Coxeter/StableReduce.lean)
reduces the word and its square before counting. It requires decidable
equality of letters and access to matrix entries, with **zero for infinity**.
It uses no group operations or equality test in $W$. The theorem
`rightAngledSpeed_eq` assumes the matrix is right-angled. The evaluator
does not check that assumption.

To insert a letter at the front of a reduced word, shuffle it right
through letters different from it that commute with it. Cancel it if it
meets an equal letter, and stop at a noncommuting letter. In the blocked
case it cannot cancel farther along the word. Indeed a shortening
would put the inserted reflection in the inversion list, so some
prefix would conjugate a simple reflection to it. By the
[star criterion](../GGT/Coxeter/Star.lean), every letter of that
prefix would commute with it. The blocking letter prevents this.
The recursion consumes a letter at each step. A reduced expression
returned by this procedure need not be a unique normal form.

For a noncyclic example add a fourth generator $v$ commuting with
none of $s,t,u$. The word $vstuv$ has length five. Its square reduces
to $vststv$ of length six. The two extra copies of $v$ in the original
expression compared with $stu$ have no effect on speed, which is two.
The [tests](../GGTTest/Coxeter/StableReduce.lean) evaluate both lengths,
the speed and a nonreduced variant. They also verify straightness of
$st$ and failure of straightness for $vstuv$.
