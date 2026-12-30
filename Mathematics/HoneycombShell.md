# Why does a honeycomb shell have 3n sites?

**Sources.** [Nakamura, Sakamoto, Mase and Nakagawa, Example 3.2 and Figure 2](https://journals.iucr.org/a/issues/2021/02/00/pl5008/index.html)
give the honeycomb coordination sequence. We count using
[Eppstein, §2, pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2)
and the neighbour table from [Graf and Porta, §3.1, equation (7)](https://arxiv.org/pdf/1207.5989#page=6).

Start at any vertex of the infinite honeycomb graph. The number of
sites at distance zero is one. At every positive integer distance $n$
it is **$3n$**. We count distinct endpoints of shortest walks in the
unweighted graph, regardless of how many walks reach each one.

## Two sites in a cell

In the [periodic net](PeriodicNets.md) the neighbours of $A(i,j)$
are $B(i,j)$, $B(i-1,j)$ and $B(i,j-1)$. For the three vectors of
Example 3.2, put $B$ at offset $v_1$ and use cell vectors
$v_1-v_3=2v_1+v_2$ and $v_1-v_2$. The three moves then have vectors
$v_1,v_3,v_2$, since $v_1+v_2+v_3=0$.

Translations preserve the site type and miss all three neighbours of
the starting site. Instead use the [two layers](HoneycombDual.md)
of the integer grid. Write $A(i,j)$ as $(-i,-j,i+j)$ and $B(i,j)$
as $(-i,-j,i+j+1)$. These triples run once through the layers of
coordinate sum zero and one. Graph distance is the sum of absolute
coordinate differences.

Subtract the starting triple from the endpoint if the start has
type $A$. Reverse the subtraction for type $B$. In both cases the
result ranges bijectively over the same two layers. Thus it suffices
to count triples with sum zero or one and sum of absolute values $n$.

## Three sectors

Set $P=\lceil n/2\rceil$ and $N=\lfloor n/2\rfloor$. The positive
coordinates sum to $P$, while the negative ones sum to $-N$.
For $n>0$ every triple has both a positive coordinate and a nonpositive
one. In cyclic order there is exactly one transition from positive to
nonpositive. Rotate so that it comes first, giving $(x,y,z)$ with
$x>0$ and $y\le 0$.

There are exactly $n$ choices for the third coordinate,
$-N\le z<P$. Each determines the other two.

* If $z\le 0$, then $x=P$ and $y=-N-z$.
* If $z>0$, then $x=P-z$ and $y=-N$.

Every such choice works. The half-open interval keeps $x$ positive
even at the last step. For $n=3$ we get $(2,0,-1)$, $(2,-1,0)$
and $(1,-1,1)$. Their three cyclic rotations apiece give nine sites.
The same count works at $n=1$, with just $(1,0,0)$ before rotation.
The [root shell calculation](G2Shell.md) also uses half-open
parametrisations but has a different set of steps.

## Lean declarations

[HoneycombShell](../GGT/Crystallography/HoneycombShell.lean) uses
`displacement` and `range_displacement` for the change of origin.
`mem_shell_iff` connects the executable shell to that sum of absolute values.
`shellTriple` indexes the triples by a rotation and the offset $z+N$.
`shellTriple_injective` and `displacement_shell` give the count
`Honeycomb.shell_card`. Use `Honeycomb.shell_zero` at the centre.

The [tests](../GGTTest/Crystallography/HoneycombShell.lean) prove
even and odd cases and check the actual search at $A(0,0)$ and
$B(3,-2)$ through radius six. These counts concern the infinite
plane. Identifying cells in a quotient can change them.
