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
