# Which ends survive a gate projection?

**Sources.** Bürger and Kurkofka, [Part I, §3, p. 538](https://doi.org/10.1002/jgt.22706)
([preprint p. 12](https://arxiv.org/pdf/2004.00594#page=12)),
call a vertex set *dispersed* if no end lies in its closure.
Fioravanti, [proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
gives the gate rule on halfspaces. We compare these two tests at one end.

## Look at one fibre at a time

Let $p$ be the [gate](Gates.md) to a set $S$ in a connected graph.
Consider $p$ as a map back into the ambient graph. Fix a graph end $e$.
A set *approaches* $e$ if it meets the component selected by $e$
after every finite deletion. The set itself need not contain a ray.

**The projection fixes $e$ if and only if no individual fibre approaches $e$.**
In particular, it fixes every end exactly when every fibre is dispersed.
There is no finite-degree hypothesis.

For example, project the integer line to its nonnegative half.
The fibre over zero contains the entire negative half, so the negative
end fails the test. Every fibre misses some sufficiently far positive
tail, so the positive end survives.

To see necessity, delete the point $a$ in the target. If a vertex
map takes $e$ to any end, it sends some component chosen by $e$ into
the surviving graph. This component misses the fibre over $a$.

For sufficiency, let $K$ be a finite deletion in the target. The
finitely many fibres over $p(K)$ miss a common component chosen by $e$.
Indeed, take the union of their witnessing deletions and include $K$
as well. If $x$ belongs to the resulting component, a shortest path
from $x$ to $p(x)$ stays in its fibre. Meeting $K$ would force
$p(x)$ into $p(K)$. Thus the path avoids $K$, as required for the
image to lie in the component chosen by $e$ after deleting $K$.
The [locally finite test](GateFibres.md) follows because an infinite
set in a connected locally finite graph approaches some end.

## When can a wall choice detect the obstruction?

Now assume a median graph with exact wall coordinates. A boundary
choice $b$ projects to the row of $a$ exactly when **every finite
sector of $b$ meets the fibre over $a$**. One direction follows
by testing the [projection rule](GateEnd.md) one label at a time.

For the other direction suppose the projected row is the row of $a$,
so $a$ belongs to $S$. In a prescribed sector take a vertex $x$.
Choose $z$ in that same sector agreeing with $b$ also on the finitely
many labels separating $x$ from $a$. The median $m$ of $x,a,z$ lies
in the sector by convexity. Every label separating $m$ from $a$
separates both $x$ and $z$ from $a$. On such a label $b$ agrees
with $m$. No vertex of $S$ can agree with $m$ there, since then the
projection rule would retain that bit. Hence $a$ lies between $m$
and each vertex of $S$. This makes $a$ the gate of $m$.

It follows that if $p$ fixes $e$, **every** boundary choice over $e$
projects to a nonprincipal choice. Indeed, a fibre meeting every
sector approaches the corresponding end. Conversely, if $e$ is
[undominated](Undominated.md), a fibre approaching it meets every
sector of some choice over it. This proves the converse for that end.
The [star product](StarProduct.md) shows why domination matters.

## Lean results

[LocalGate](../GGT/Ends/LocalGate.lean) proves
`SimpleGraph.MapsEnd.not_approaches_fibre`,
`SimpleGraph.IsGate.mapsEnd_iff_fibres` and, in
`SimpleGraph.WallDual.Boundary`, `gateRow_eq_iff_adherent`,
`nonprincipal_of_mapsEnd` and `mapsEnd_iff_nonprincipal`.
The [product tests](../GGTTest/Ends/StarProduct.lean) use the last
criterion. The half-line calculation is illustrative.
