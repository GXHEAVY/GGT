# Why do many ends force expansion?

[Lyons and Peres, *Probability on Trees and Networks*, Exercise 7.3 and the proof of Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf)
count branching points using the boundary of a finite set. Exercise 7.24
concerns ends in invariant percolation on amenable transitive graphs.
Here we give a deterministic argument using disjoint finite cuts and obtain
a quantitative bound. We do not formalise the probabilistic assertions.

Let $D$ be a connected locally finite graph with a group of automorphisms
having finitely many vertex orbits. If $D$ has at least three ends, there
exists a positive integer $k$ such that every finite set $S$ satisfies
$$|S| \le k|\partial S|.$$
The boundary counts distinct **outside vertices** adjacent to $S$.

## Counting cuts at the boundary

Suppose $S$ contains $n>0$ disjoint connected sets. Removing any one
of them from the full graph leaves at least three infinite components.
Then $|\partial S|\ge n+2$. Here is the
[counting argument](../GGT/Ends/CutCount.lean).

Each infinite component of each cut meets the boundary. Indeed, take an
end in that component and follow its choice after removing all of $S$.
That smaller component touches $S$ by an edge.

More generally let $X$ be any finite set meeting all these infinite
components. One cut needs three witnesses. For the induction step choose
an inclusion-maximal component $U$ among the components of all the cuts,
and let $K$ be its cut. All other cuts lie in $U$. Otherwise one lies
entirely outside $U$, and the component on its complement containing
$K$ also contains $U$, contradicting maximality.

Choose points $x,y$ of $X$ in two different infinite components of the
complement of $K$, both different from $U$. Every other cut sees $x$ and
$y$ in the same component as $K$. Discarding $K$ and $x$ therefore
preserves the witness condition, since $y$ can take the place of $x$.
This removes one witness per cut until the last cut needs three.

## From one cut to a uniform estimate

Choose a finite cut separating three ends. Every vertex lies within a
fixed distance of the orbit of a basepoint, so some radius $r$ lets
every closed ball of radius $r$ contain a translate of this cut.
Increasing a finite cut preserves separation of the three ends. Every
ball of radius $2r$ contains at most a common number $M$ of vertices,
again by the orbit bound.

[Pack balls](../GGT/Ends/Packing.lean) by choosing a maximal family of
centres in $S$ more than $r$ from the boundary and pairwise more than
$2r$ apart. Their radius-$r$ balls are disjoint and lie in $S$. The
counting argument bounds the number of centres by $|\partial S|$.
Every vertex of $S$ lies within $2r$ of a centre or of a boundary
vertex. At most $2|\partial S|$ doubled balls therefore cover $S$.
We may take $k=2M$.

See [`InvariantUnder.expansion_of_three_ends` and `Group.Generators.expansion_of_infinite_ends`](../GGT/Ends/Expansion.lean).
For a nonabelian free group of finite rank, the [tree bound](Trees.md)
gives a better constant for the standard basis. The
[examples](../GGTTest/Ends/Expansion.lean) here allow **any** finite
generating family, even one whose Cayley graph has cycles. The proof
allows the constant to depend on that family.
