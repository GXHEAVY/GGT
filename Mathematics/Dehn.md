# Shortcuts, finite presentations and the word problem

[Löh, Proposition 6.4.6, Theorem 6.4.7 and Lemma 6.4.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178)
explain how a geometric shortcut gives a word algorithm. [Alonso et al.,
Theorem 2.16](https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/MSRInotes2004.pdf#page=27)
relate the algorithm to a linear isoperimetric inequality.

Choose any finite generating family for a word-hyperbolic group. We obtain
a finite presentation on those generators and a finite list of shortening
rules. If a word of length $n$ represents the identity, at most $n$ applications
of the rules suffice to reduce it to the empty word.

## Finding a short block

Use the [Gromov product convention](Hyperbolicity.md). Fix an integer
$r>2\delta$. The partial products of a nonempty null word form a closed
sequence with steps of length at most one. If the word has at most $2r$
letters we can replace the entire word by the empty word.

Otherwise suppose each block of at most $2r$ letters is shortest. Start at
$o$ and choose a farthest vertex $p$ along the sequence. Since the first
$r$ steps are shortest, $d(o,p)\ge r$. There are at least $r$ steps on
either side of $p$. Take $x$ and $y$ exactly $r$ steps before and after it.
Then $d(p,x)=d(p,y)=r$ and $d(x,y)=2r$. The four-point inequality gives

$$
d(o,p)+2r\le \max\{d(o,x)+r,d(o,y)+r\}+2\delta
           \le d(o,p)+r+2\delta.
$$

This contradicts $r>2\delta$. The [metric argument](../GGT/Metric/Shortcut.lean)
allows repeated vertices, including stationary steps. Applied to [partial
products](../GGT/Presentation/Shortcut.lean), it supplies a contiguous
block $u$ of length at most $2r$ and a strictly shorter word $v$ representing
the same element.

## Counting relations

Take all such pairs $(u,v)$. A finite alphabet and a length bound give a
finite table. For each pair use the relator $uv^{-1}$ in the free group.
Replacing $u$ in $aub$ gives $avb$ and the identity

$$
aub = \big(a(uv^{-1})a^{-1}\big)(avb)
$$

in the free group. Each replacement costs one conjugate. Induction on word
length expresses any null word as a product of at most its length in
conjugates. Conversely, the relators map to the identity, so their normal
closure is exactly the kernel. This supplies Mathlib's `Group.Presentation`.

[`Group.HasAreaLE`](../GGT/Presentation/Filling.lean) counts conjugates of
relators or their inverses. The [linear bound](../GGT/Presentation/Dehn.lean)
has constant one for the presentation just constructed. We have not compared
the optimal filling functions of different presentations.

## Running the test

[Dehn's algorithm](../GGT/Presentation/Algorithm.lean) looks for the leftmost
matching block, breaking ties by table order. Each step preserves the group
element and strictly decreases length. If no rule applies to a nonempty
word, completeness of the table rules out the identity. The algorithm can
stop after at most the initial length in replacements. This bounds the
number of replacements, not the time used to search for them.

The theorem `Group.WordHyperbolic.exists_dehn_algorithm` proves existence
of a suitable table. Deciding equalities in the group to build that table
would already require the ability to solve instances of the word problem.
The executable test takes the table as input and uses equality only on letters.

For a [free basis](../GGT/FreeGroup/Dehn.lean), list both ways of cancelling
each letter with its inverse. Mathlib's reduced-word theorem proves the table
complete. Here is an example on two generators.

```lean
import GGT.FreeGroup.Dehn

#eval Group.DehnRule.accepts (FreeGroup.cancellationTable [0, 1])
  [(0, true), (1, true), (1, false), (0, false)]
```

The inner pair cancels first, exposing the outer pair. See the
[executable checks](../GGTTest/Presentation/Algorithm.lean) for a commutator
that survives and the [presentation examples](../GGTTest/Presentation/Dehn.lean)
for arbitrary finite generators.
