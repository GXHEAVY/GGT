# How much of a group can we see from one point?

**Source.** Yaroslav Vorobets, [*Notes on the Schreier graphs of the Grigorchuk group*](https://arxiv.org/abs/1112.4574),
§4, describes how paths encode words in a group action. Section 7 gives the
binary tree action used below. We allow edges to be traversed backwards, derive
the counting criterion from the orbit map and compute the level-three example in Lean.

Suppose we can apply any generator or its inverse to a point, up to $r$ times.
How many different points can we reach? When does that count tell us how many
different group elements we can form?

In the first Grigorchuk group, consider the binary words of length three. Here is
one route from `111` to `110`, with the moves written in the order we take them.

```text
111 ─a─ 011 ─b─ 001 ─a─ 101 ─b─ 100 ─a─ 000 ─b─ 010 ─a─ 110
```

The endpoints have the same parent in the binary tree. In the graph of generator
moves they are **seven steps apart**, even with all four generators available.
Starting at `111`, the number of points reachable in at most $r$ steps is exactly

$$
\min(r+1,8).
$$

This count already loses information at radius one. The identity and the
nonidentity generator $b$ both fix `111`. A general result tells us exactly when
this happens, even in examples where no single generator fixes the starting point.

## Two balls and an orbit map

Let a group $G$ act on the left on a set $X$. Choose a generating family $S$.
The **word length** $|g|_S$ is the fewest letters from the generators and their
inverses needed to express $g$. The **word ball** $B_S(r)$ consists of the group
elements of word length at most $r$. Different words for the same element count once.

The **Schreier graph** has one vertex per point of $X$ and an edge from $z$ to
$s \cdot z$ for each generator $s$. We allow travel in both directions. Write
$B_X(x,r)$ for the points reachable from $x$ in at most $r$ steps, including $x$.

**The ball formula.** For every nonnegative integer $r$,

$$
B_X(x,r) = \{g \cdot x \mid g \in B_S(r)\}.
$$

To see this, read a path as a sequence of moves. A backwards step contributes the
inverse generator. With a left action, taking a step labelled $s$ and then a step
labelled $t$ gives $(ts) \cdot x$. Reading the moves in reverse order therefore
gives a product with one letter per step. Conversely, any word gives a path of
the same length by applying its rightmost letter first. A shortest representative
of each $g$ in the word ball gives the required path.

This works with infinitely many generators and with several orbits. For example,
when $G$ acts on itself by left multiplication, the unique element carrying $x$
to $y$ is $yx^{-1}$. The test for membership in the ball is then $|yx^{-1}|_S \le r$.

## Why twice the radius appears

Suppose now that the generating family is finite. Both balls are finite. The orbit
map $g \mapsto g \cdot x$ sends the word ball onto the Schreier ball, so

$$
|B_X(x,r)| \le |B_S(r)|.
$$

**Equality holds exactly when the identity is the only element of word length
at most $2r$ fixing $x$.** The elements fixing $x$ form its stabiliser.

* If distinct $g,h$ in the word ball give the same point, then $g^{-1}h$ fixes
  $x$. It is nontrivial and its word length is at most $r+r$.
* Conversely, suppose a nontrivial element fixing $x$ has a word of length at most
  $2r$. Split the word into two parts of length at most $r$, with products $a,b$.
  Since $ab$ fixes $x$, we have $b \cdot x = a^{-1} \cdot x$. Both $b$ and
  $a^{-1}$ belong to the word ball. They are distinct because $ab$ is nontrivial.

In particular, the generator $b$ fixing `111` forces **strict inequality at every
positive radius** in our example.

## How the seven-step claim was checked

Expand the ball one step at a time. Keep every point already reached, add its
images under each generator and inverse, and discard duplicate points. This
requires an enumeration of the generators and a way to compare vertices for
equality. We never need to decide equality of arbitrary group elements.

Lean proves that this computation gives exactly the path-defined ball. On level
three the computed ball about `111` excludes `110` at radius six and contains it at
radius seven. The balls of radii seven and eight coincide. Once a step adds no
vertices, repeating that same expansion can never add any, which proves the
formula for all larger radii.

## Where to find the proofs

The [general development](../GGT/GroupAction/SchreierBall.lean) uses Mathlib's
[Schreier graphs](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/Quiver/Schreier.lean)
and [word length](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Geometry/Group/WordMetric.lean).
The [Grigorchuk application](../GGT/Grigorchuk/SchreierBall.lean) uses the tree action
described in the [README](../README.md). The table lists the Lean declarations.

| Result | Declaration |
| --- | --- |
| Ball formula | `Group.Generators.schreierBall_eq_image` |
| Left regular action | `Group.Generators.mem_schreierBall_mul_iff` |
| Size bound and equality criterion | `Group.Generators.ncard_schreierBall_le`, `Group.Generators.ncard_schreierBall_eq_iff` |
| Correctness of the computation | `Group.Generators.mem_schreierBallFinset` |
| Seven steps are necessary and sufficient | `Grigorchuk.mem_schreierBall_111_110` |
| Exact sizes and strict inequality | `Grigorchuk.ncard_schreierBall_111`, `Grigorchuk.ncard_schreierBall_111_lt` |

To apply the ball formula to a different action, import just the general module.
For example, the following proof turns a bound on word length into reachability.

```lean
import GGT.GroupAction.SchreierBall

example {G ι X : Type*} [Group G] [MulAction G X] (S : Group.Generators G ι)
    (x : X) (g : G) (r : ℕ) (h : S.wordLength g ≤ r) :
    g • x ∈ S.schreierBall x r :=
  S.mem_schreierBall_iff.mpr ⟨g, h, rfl⟩
```
