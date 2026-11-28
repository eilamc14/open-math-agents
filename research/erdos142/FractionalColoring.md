# Fractional coloring and weighted progression-free sets on an interval

Fix $k\ge3$. Write $r(n)=r_k(n)$ for the maximum size of a subset of $[n]=\{1,\ldots,n\}$ containing no nonconstant arithmetic progression of length $k$, and $f(n)=r(n)/n$. Let $\chi_f(n)$ be the fractional chromatic number of the hypergraph whose vertices are $[n]$ and whose edges are those progressions. A fractional coloring assigns nonnegative weights to progression-free sets, covering each integer with total weight at least one. Its cost is the sum of its weights.

At a set of lengths of logarithmic density one,
$$
\chi_f(n)=(1+o(1))\frac{n}{r(n)}.
$$
Equivalently, at these lengths every nonnegative weighting of $[n]$ has a progression-free subset carrying at least $(1-o(1))f(n)$ of its total weight. The error is uniform over the weights, even if they are chosen after seeing $n$. Constant weights attain exactly $f(n)$. Taking indicator weights gives the lower bound for every subset of $[n]$. In particular the Hall ratio $\max_{\varnothing\ne S\subseteq[n]} |S|/r_k(S)$ lies between $n/r(n)$ and $\chi_f(n)$, so the full interval is asymptotically extremal for that ratio at the same lengths. Reiher, Rödl and Sales studied this weighted property for hypergraphs of progressions on sparse integer sets. [Colouring versus density, §2.2](https://arxiv.org/abs/2311.08556)

## A finite coloring by translates

For any positive $n,L$ take an extremizer $A\subseteq[L]$. For $1-L\le t\le n-1$ use $(t+A)\cap[n]$. Every integer $i\in[n]$ lies in exactly $r(L)$ members, counting multiplicities, by taking $t=i-a$ once for each $a\in A$. Giving each member weight $1/r(L)$ supplies the upper bound below. Summing the covering inequalities over all vertices supplies the lower bound because each independent set has size at most $r(n)$.
$$
\frac{n}{r(n)}\le\chi_f(n)\le\frac{L+n-1}{r(L)}.
$$
The same count shows directly that for any real weights $w_i$ one of the translates captures at least $r(L)\sum_iw_i/(L+n-1)$. A project-local Lean proof checks the finite weighted statement for all $k\ge2$. Fox and Hunter also use translates of progression-free sets in their work on integer colorings. [Lean proof](WeightedRestriction.lean) · [Fox–Hunter, §2](https://arxiv.org/abs/2606.02541)

## Mean error at all cutoffs

Set $g(n)=\chi_f(n) f(n)$ and $\alpha=1/\lceil\log_2 k\rceil$. Taking $L=n$ yields $1\le g(n)\le2-1/n$. For $X\ge3$,
$$
\sum_{n\le X}\frac{g(n)-1}{n}
\ll_k (\log X)^\alpha\log(2+\log X).
$$
For any fixed $\varepsilon>0$, the harmonic mass of the lengths $n\le X$ with $g(n)\ge1+\varepsilon$ is $O_{k,\varepsilon}((\log X)^\alpha)$.

To see this, let $D(j)=-\log f(2^j)$. Bisection makes $D$ nondecreasing, and the Rankin–Behrend bound gives $D(j)\ll_k 1+j^\alpha$. Covering a long interval by translates of $[a]$ gives $f(s)\le(1+a/s)f(a)$ for all positive $a,s$. Fix $1\le t\le J$, $t\le j\le J$, and $2^j\le n<2^{j+1}$. Use $a=2^{j-t}$ and $L=2^{j+t+1}$ in the last estimate and the translate coloring. This gives
$$
0\le\log g(n)\le D(j+t+1)-D(j-t)+2^{1-t}.
$$
Each nonnegative increment of $D$ occurs at most $2t+1$ times when summing over $j$. Each interval $[2^j,2^{j+1})$ has harmonic mass at most one. Since $g-1\le2\log g$, the sum through $X$ with $J=\lfloor\log_2 X\rfloor$ is $O(t+(2t+1)D(J+t+1)+J2^{-t})$. Use $t=\lceil\log_2(J+1)\rceil$ for the mean bound, treating bounded $J$ separately. For the fixed tolerance claim, choose a constant $t$ with $2^{1-t}<\tfrac12\log(1+\varepsilon)$ and count only the dyadic intervals exceeding this tolerance. A logarithmic-density-one set on which $g(n)\to1$ follows, for example, by discarding $g(n)-1>(\log n)^{-(1-\alpha)/2}$. [O’Bryant’s lower bound](https://arxiv.org/abs/0811.3057) · [Lean dyadic estimates for the Behrend case](GeometricScales.lean)

## Weighted maxima for long progressions

Prescribe any nonnegative $h(n)=o((\log n)^{1-\alpha})$. There is a set $G$ of logarithmic density one such that the following holds uniformly. Suppose $w$ is any finite nonnegative linear combination of indicators of arithmetic progressions contained in $[n]$, each with at least $n\exp(-h(n))$ points. The progressions may overlap and their common differences may vary. For $n\in G$, the largest weight of a progression-free set is
$$
(1+o(1))f(n)\sum_{i=1}^n w_i.
$$
A translate of a long-interval extremizer supplies the lower bound for arbitrary weights. For the upper bound, a progression with $m$ points can contain at most $r(m)$ points of an independent set, by taking affine preimages. Sum this bound with the given coefficients. The estimate is uniform even when the mean weight tends to zero.

Here are the good-scale details. Group the dyadic exponents in $J\le j<2J$, with $J$ itself a power of two. Choose $t$ large enough that $2^t\ge J^2\exp(\max_{2^J\le n<2^{2J}}h(n))$, rounding up to the least such integer. Then $t=o(J^{1-\alpha})$. The total of the increments $D(j+t+1)-D(j-t)$ in the group is $O_k(tJ^\alpha)$. Outside $o(J)$ exceptional exponents the increment is $o(1)$, by Markov's inequality with threshold $\sqrt{tJ^{\alpha-1}}$. Their dyadic intervals have exceptional harmonic mass $o(J)$, and summing over the groups gives $o(\log X)$ through $X$. For every remaining $j$ use $a=2^{j-t}$ and $L=2^{j+t+1}$. Whenever $n\exp(-h(n))\le m\le n$ one has $a/m\le J^{-2}$ and $n/L\le J^{-2}$. Thus $f(m)\le(1+a/m)f(a)=(1+o(1))f(L)\le(1+o(1))f(n)$, where the last inequality covers $[L]$ by intervals of length $n$. Conversely $f(n)\le(1+n^{-1}a)f(a)=(1+o(1))f(L)$. This proves the bound used in both directions. Related good-scale density comparisons appear in the counting literature. [Balogh–Liu–Sharifzadeh](https://arxiv.org/abs/1605.03172) · [Pollard and Codex, §4](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex)

For a single near-extremizer $A$ with $|A|\ge(1-\eta)r(n)$ and $\eta=o(1)$, partitioning $[n]$ into such affine cells gives another consequence. If $f(m)\le(1+\delta)f(n)$ at every cell size, its normalized count in each cell is at most $(1+\delta)/(1-\eta)$ times that cell's share of $[n]$. Summing the positive excesses gives total variation at most $(\delta+\eta)/(1-\eta)$. A uniform relative lower bound for every small cell requires additional control, since deleting a least-populated cell of an equal $K$-cell partition costs at most $r(n)/K$ points. The affine capacity bound and a finite interval-by-residue partition estimate are checked in Lean. These results compare extremal quantities with $r_k(n)$ and leave its numerical asymptotic open. [Lean partition estimates](PartitionDeficit.lean)

## A comparison at every interval length

Write $f_k(n)=r_k(n)/n$ for $n\ge1$. For every $k\ge2$, source length $n\ge1$, and target length $N\ge1$, put $g=\lfloor(N-1)/(k-1)\rfloor$. There is a collection of $n+g$ progression-free subsets of the target such that each target site belongs to exactly $r_k(n)$ members, counting multiplicities. In particular,
$$
 N r_k(n)\le(n+g)r_k(N),\qquad
 \chi_f(N)\le\frac{n+g}{r_k(n)}.
$$
Use an extremizer on the first $n$ sites of a period of length $n+g$, leave the remaining $g$ sites empty, and take every translation before restricting to the target. A progression in the target has step at most $g$. It cannot jump across the gap, and the extremizer forbids a progression within one period. For any weights the mean weight retained is $r_k(n)/(n+g)$ times the total weight. [Lean weighted and cardinal bounds](PeriodicRestriction.lean)

The gap term is attained in the cardinal bound. For odd $k\ge3$ take $n=2k-1$ and $N=k$. At length $2k-1$ every step-one progression contains the middle point $k$. The only step-two progression contains it as well because $k$ is odd. Thus $r_k(2k-1)=2k-2$, while $r_k(k)=k-1$. The inequality is then equality with $g=1$.

With $n=N$ we get $1\le\chi_f(N) f_k(N)\le1+1/(k-1)$ simultaneously for every $N$. The order of the error in $k$ is necessary. At $N=2k-1$ with $k$ odd, deleting a uniformly chosen residue class modulo $k$ hits every progression of step one or two, so $\chi_f(N)\le k/(k-1)$. Any single $k$-edge gives the reverse inequality. Consequently $\chi_f(N)f_k(N)=1+1/(2k-1)$.

## Relative density when the progression length grows

For a prime $p\le k$, replacing every point of an extremizer by its $p-1$ nonzero low digits in base $p$ gives $r_k(pn)\ge(p-1)r_k(n)$. A progression with step prime to $p$ hits the missing residue; for a step divisible by $p$ the high digits form an ordinary progression. This is the same digit principle as the cyclic product of Halbeisen and Halbeisen. Brown and Freedman used prime digits in their bounds on interval hitting sets. [Cyclic product theorem](https://doi.org/10.4171/EM/16) · [Brown–Freedman](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) · [Lean integer product and iteration](PrimeDigitScale.lean)

For arbitrary $N\ge n\ge1$, let $j$ be the least nonnegative integer with $p^j n\ge N$. Applying the periodic comparison to the enlarged source and once in reverse gives
$$
 \frac{(1-1/p)^j}{1+\lfloor(N-1)/(k-1)\rfloor/(p^j n)}
 \ \le\ \frac{f_k(N)}{f_k(n)}\ \le\
 1+\frac{\lfloor(n-1)/(k-1)\rfloor}{N}.
$$
Take the largest prime $p\le k$, so that $p\asymp k$ by Bertrand's postulate. The lower bound loses at most $O(1/k+\log(N/n)/(k\log k))$ in logarithmic density, and the upper bound has logarithm at most $1/(k-1)$. Thus, as $k\to\infty$,
$$
 r_k(N)=(1+o(1))\frac{N}{n}r_k(n)
 \quad\text{whenever}\quad \log(N/n)=o(k\log k).
$$
There is no restriction on the size of $n$ relative to $k$ and no exceptional set of lengths. Taking $n=1$ recovers a regime of asymptotically full density. For fixed $k$, the finite inequality still constrains changes of scale while leaving the asymptotic value of $r_k(N)$ open. [Lean finite transfer](PeriodicRestriction.lean)

## The first change in the fractional chromatic number

Let $s$ be the smallest prime factor of $k\ge2$. For $N<k$ the fractional chromatic number is one. For $N\ge k$ its first change from the single-edge value occurs exactly at
$$
 N_0=s(k-1)+1.
$$
Indeed if $k\le N<N_0$, every possible positive step is less than $s$, so it is coprime to $k$. Deleting each residue class modulo $k$ in turn gives a fractional coloring of weight $k/(k-1)$, which is sharp on a single $k$-edge.

At $N=N_0$, let $E=\{1+js:0\le j<k\}$. Along with $E$, use the pairs of length-$k$ consecutive windows starting at $x$ and $x+1$ for $x=1+js$, $0\le j<k-k/s$. All these windows fit in $[N_0]$. This gives $L=2(k-k/s)+1$ edges with multiplicity. Every hitting set has at least $L+1$ incidences with these edges. Otherwise every edge has exactly one hit. Subtracting the two window equations at $x$ gives equal hit indicators at $x$ and $x+k$. The hit indicators on $E$ therefore repeat a block of length $k/s$ exactly $s$ times. Its hit count cannot be one.

Give each vertex weight equal to its number of incidences with the selected edges. The total weight is $kL$, and each independent set has weight at most $(k-1)L-1$. Any fractional coloring must therefore have weight at least $kL/((k-1)L-1)>k/(k-1)$. The same bound persists for larger intervals by restriction.
