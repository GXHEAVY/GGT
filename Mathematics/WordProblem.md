# When do two words in the first Grigorchuk group agree?

[Lysenok, Myasnikov and Ushakov, §2.2, Algorithm 2.4](https://arxiv.org/pdf/0808.2502#page=6)
split a word into two shorter problems on the binary tree. Their decision
tree uses conjugation. Our [Lean algorithm](../GGT/Grigorchuk/WordProblem.lean)
computes a Boolean directly. It handles single letters separately so that
every recursive call decreases the length.

## From equality to the identity

The [four generators](../GGT/Vendor/Grigorchuk/Basic.lean) act on the rooted
binary tree. The letter $a$ exchanges the left and right subtrees. The other
letters fix the first level and act on its two subtrees by

$$
b=(a,c),\qquad c=(a,d),\qquad d=(1,b).
$$

All four are involutions. To decide whether $u$ and $v$ represent the same
element, append the reverse of $v$ to $u$ and test the result for the
identity. Reversal gives the inverse by `eval_reverse`. The theorem
[`eval_eq_iff`](../GGT/Grigorchuk/WordProblem.lean) proves this reduction
for every pair of words.

## The test

1. Reduce the word. Cancel two equal neighbours. Replace two distinct
   neighbours from $b,c,d$ by the third letter. The resulting word alternates
   between $a$ and letters from $b,c,d$. These operations preserve its action.
2. Accept the empty word. Reject any single letter. In particular, $d$
   fixes the first level but acts by the nonidentity element $b$ on the right.
3. For a longer reduced word, reject if the number of occurrences of $a$
   is odd. The two subtrees are then exchanged.
4. Otherwise test both section words recursively. Accept exactly when
   both pass. An automorphism fixing the first level is the identity
   precisely when it acts trivially on both subtrees.

To compute the sections, read from right to left because the last letter
acts first. Start with two empty words. Each $a$ exchanges them and toggles
the swap flag. For any other letter prepend the two entries of its pair
above, using the empty word for $1$. The lemma `eval_sections` identifies
the resulting pair and flag with the original tree automorphism.

## Why the test terminates

The reduction never increases length. A reduced word of length at least
two contains an $a$, which contributes no letters to either section.
Every other letter contributes at most one to each. Thus each section
is shorter than the original input, as proved by `length_sections_lt`.
The empty word needs its own stopping rule because both its sections
are empty again. The theorem `isTrivial_iff` proves correctness. The running
time of this implementation is outside the proof.

## A word that fixes the first level

For $(ad)^2$ the two swaps cancel and both section words are $b$.
Each fails the single-letter test. Squaring again gives $bb$ in each
subtree, and both reduce to the empty word. Thus $ad$ has order four.
The [regression checks](../GGTTest/Grigorchuk/WordProblem.lean) exercise
both outcomes as well as the stopping cases.

```lean
import GGT.Grigorchuk.WordProblem

open Grigorchuk

example (u v : Word) : eval u = eval v ↔ isTrivial (u ++ v.reverse) = true :=
  eval_eq_iff u v
```

## Which group?

[Grigorchuk's family](https://doi.org/10.1070/IM1985v025n02ABEH001281)
depends on a sequence of three symbols. In our indexing the sequence
$2,1,0,2,1,0,\ldots$ gives the first group, by
[`Gω_first`](../GGT/Grigorchuk/Omega.lean). The test above uses the
specific recursion of that group. Its [torsion and growth proofs](Grigorchuk.md)
use related estimates on the two sections.
