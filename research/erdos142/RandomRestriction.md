# How random sampling scales the progression-free maximum

Fix an integer $k\ge3$. For a finite set $S$ of integers let $r_k(S)$ be the largest size of a subset containing no nonconstant $k$-term arithmetic progression, and let $I_k(S)$ count all such subsets, including the empty set. Write $r(n)=r_k([n])$ and $\alpha=1/\lceil\log_2 k\rceil$. Take independent uniform variables $U_i$ in $[0,1]$ and set $S_n(p)=\{i\le n:U_i\le p\}$. Unsubscripted logarithms are natural.

**Theorem.** Prescribe any sequence $0<p_0(n)\le1$ such that
$$
\log(1/p_0(n))=o\big((\log n)^{1-\alpha}\big).
$$
There is a deterministic set $G$, depending on $k$ and $p_0$, with $\sum_{n\le X,\,n\notin G}1/n=o(\log X)$. With probability one, as $n\to\infty$ through $G$, simultaneously for all $p_0(n)\le p\le1$,
$$
r_k(S_n(p))=(1+o(1))p\,r(n),\qquad
\log_2 I_k(S_n(p))=(1+o(1))p\,r(n).
$$
The errors are uniform in $p$. On the same lengths $r(\lfloor pn\rfloor)=(1+o(1))p\,r(n)$ throughout this range. Thus, for example, an interval sampled at rate $1/\log n$ typically has the same progression-free maximum to first order as a full interval of length $\lfloor n/\log n\rfloor$.

The deterministic count at $p=1$ on a set of logarithmic density one is due to Pollard and Codex. Their proof refines the containers of Morris, Ortega and Rué in two stages. Here the allowed number of containers is set by the number of points expected to survive in a sampled extremizer. Balogh, Liu and Sharifzadeh's random upper bound applies down to polynomial sampling rates and is expressed in terms of a deterministic density upper bound. Our assertion compares with the actual extremal size, on the stated set of lengths and sampling rates. [Pollard manuscript](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex) · [Morris–Ortega–Rué, §§3–5](https://arxiv.org/html/2607.17746v1) · [Balogh–Liu–Sharifzadeh, Corollary 1.5](https://arxiv.org/html/1605.03172)

## Locating the scales

Put $f(s)=r(s)/s$ and $D(j)=-\log f(2^j)$. Subadditivity makes $D$ nondecreasing. The Behrend–Rankin lower bound gives $0\le D(j)=O_k((1+j)^\alpha)$. Splitting a longer interval into blocks of length $s$ and a final remainder also gives $f(v)\le(1+s/v)f(s)$ for $v\ge s$. [Rankin-type lower bound](https://arxiv.org/abs/0811.3057) · [Lean sliding-window and interval estimates](GeometricScales.lean)

For a power of two $J$, consider $J\le j<2J$ and $2^j\le n<2^{j+1}$. Define
$$
h=\max\big\{\log(2J),\max_{2^J\le n<2^{2J}}\log(1/p_0(n))\big\},\quad
\eta=\sqrt{h/J^{1-\alpha}},\quad m=\lfloor n e^{-48kh}\rfloor .
$$
Here $h=o(J^{1-\alpha})$, so $\eta\to0$ and $m=n^{1-o(1)}$. Use buffer widths $W=\lceil(48k+4)h/\log2\rceil$ and $H=\lceil4h/\log2\rceil+1$. Keep the index $j$ if $D(j+H)-D(j-W)\le\eta$. For large $J$, $W<J$. Summing these differences counts each nonnegative increment of $D$ at most $W+H$ times. The excluded index count is $O_k(hJ^\alpha/\eta)=O_k(\eta J)=o(J)$. Each excluded integer shell has harmonic mass at most one. Adding complete blocks up to $\log_2 X$, with at most one partly used block bounded by its full mass, gives the asserted logarithmic density.

For a retained $j$ put $a=2^{j-W}$ and $b=2^{j+H}$. Then $f(a)/f(b)\le e^\eta$. Uniformly at $s=n,m$ and $s=\lfloor pn\rfloor$ for $p\ge p_0(n)$, we have $a/s=O(e^{-4h})$ and $s/b=O(e^{-4h})$. In consequence
$$
\frac{f(b)}{1+s/b}\le f(s)\le(1+a/s)f(a).
$$
In particular $f(m)\le(1+2\eta)f(n)$ for large $J$, and the asserted uniform comparison at $\lfloor pn\rfloor$ follows since $p_0(n)n\to\infty$.

## A finite count of obstructions

Fix $1\le m\le n$. Let $B\subseteq[n]$ and let $\mathcal D$ be a family of subsets of $B$, each of size between $2$ and $k$, such that every $k$-term progression in $B$ contains a member of $\mathcal D$. Write $R=r(m)$ and $\Delta=|B|-nR/m$. If $\Delta\ge4R$, then for an absolute constant $c_*>0$,
$$
|\mathcal D|\ge c_*\,\frac{\Delta^2}{R\log(2n)}. \tag{1}
$$
For a stride $1\le d\le D_*=\lfloor\Delta/(2R)\rfloor$, split each residue chain modulo $d$ in $[n]$ into consecutive pieces of at most $m$ terms, using at most $n/m+d$ pieces in total. In each piece delete one site from every contained member of $\mathcal D$. The rest of $B$ in that piece is progression-free and has size at most $R$, by passing to indices. The pieces thus contain at least $\Delta-dR\ge\Delta/2$ distinct members of $\mathcal D$.

Give each prime stride $d$ weight $\log d$. A member contained in a piece for this stride has two distinct sites whose difference is divisible by $d$. The total weight per member is at most $\log n$, and a member appears in at most one piece per stride. Summing gives (1), since $\sum_{d\le D_*,\, d\ {\rm prime}}\log d\gg D_*$ for integer $D_*\ge2$ and $D_*\ge\Delta/(4R)$. This uses the usual Chebyshev lower bound. One may also take $\mathcal D$ to be the progressions themselves. The von Mangoldt version of the weighted double count is checked in Lean. [Lean double count and divisor bound](StrideCover.lean)

## Containers small enough for random sampling

Write $r=r(n)$. A container is a set that can contain a progression-free set. We require one family that covers every progression-free subset of $[n]$. Put $\lambda=e^{4h}$ and $q=e^{-10h}$.

1. The successive families in the proof of Morris–Ortega–Rué Theorem 5.4 cover all progression-free sets at each stage. When the current size bound is $ur$, their cost in log family size to halve the bound is $O_k(r/u)$. Stop at the first dyadic bound in $(\lambda r,2\lambda r]$ or use $[n]$ alone if $n\le2\lambda r$. Summing the geometric costs gives log family size $O_k(r/\lambda)$, and every resulting host $C$ has at most $2\lambda r$ sites. The constant in the stage bound is uniform above its fixed lower cutoff. [Theorem 5.4, properties (a)–(c)](https://arxiv.org/html/2607.17746v1#S5)
2. Apply the Campos–Samotij container theorem to the hypergraph of progressions on each host $C$, at parameter $q$. Each child $B$ has a cover $\mathcal D$ as in (1) with $\sum_{E\in\mathcal D}q^{|E|}\le q|B|$. Edges larger than $k$ can be discarded. Each fingerprint lies in $C$ and has size at most $8k^2q|C|$. The binomial entropy bound therefore gives log number of children per host at most $O_k(q|C|\log(e/q))$. This estimate also holds when the integer fingerprint bound is zero. [Campos–Samotij formulation, Theorem 3.6](https://arxiv.org/html/2607.17746v1#S3)
3. Suppose $|B|\ge(1+8\eta)r$. Then $\Delta\ge 2\eta |B|$ for sufficiently large $J$ and $|B|/R\gg n/m$ by the comparison at $m$. In particular $\Delta/R\gg\eta n/m\to\infty$. Formula (1) gives $|\mathcal D|\gg_k\eta^2(n/m)|B|/\log(2n)$. The cover's weight gives $|\mathcal D|\le q^{1-k}|B|$. These bounds conflict for large $J$, since $n/m\ge e^{48kh}$, $q^{1-k}=e^{10(k-1)h}$, $\eta^{-2}\le J$ and $\log(2n)=O(J)$. Thus every child has at most $(1+8\eta)r$ sites.

For the final family of $M$ children this proves
$$
\log M\ll_k r\big(e^{-4h}+he^{-6h}\big)\le r e^{-3h}
$$
for all sufficiently large $J$. The family depends only on the interval and the prescribed cutoff.

## Simultaneous sampling

Fix one maximum progression-free set $A$ in the interval. Write $\gamma=\max\{\sqrt{\eta},J^{-1/4}\}$. Test sampling rates on a multiplicative grid from $p_0(n)$ to $1$ with successive ratio at most $1+\gamma$. The grid has $O(1+h/\gamma)$ points, including the endpoint $1$.

At any grid point $p$, the random variable $|A\cap S_n(p)|$ has mean $pr$. Every child intersection is a sum of independent indicators of mean at most $(1+8\eta)pr$. The binomial Chernoff inequalities, or domination by a binomial with $\lceil(1+8\eta)r\rceil$ trials, show that except with probability at most $(M+1)e^{-c\gamma^2pr}$, the former is at least $(1-\gamma)pr$ and every latter is at most $(1+8\eta+3\gamma)pr$, for an absolute $c>0$ and large $n$.

The union bound is summable even after summing over the grid and all retained $n$. Indeed $p_0(n)\ge e^{-h}$, $\gamma^2\ge J^{-1/2}$, and $\log M/(\gamma^2p_0(n)r)\le J^{1/2}e^{-2h}=o(1)$. Also $\gamma^2 p_0(n)r=n^{1-o(1)}$. By the first Borel–Cantelli lemma the intersection bounds hold eventually on one probability-one event. Monotonicity in $p$ under the uniform-label coupling interpolates between grid endpoints at a further relative cost $1+\gamma$.

Every subset of $A\cap S_n(p)$ is progression-free. Conversely every progression-free subset of the sample belongs to one of the child intersections, and $\log_2 M=o(p_0(n)r)$. The two stated asymptotic estimates follow. The full proof is mathematical prose. The project-local Lean development checks the deterministic extremal sandwich, including its identification with the Erdős extremal number on a full interval. [Lean proof](RandomRestriction.lean)

## A bound at every interval length

There is also a weaker comparison for arbitrary lengths. For fixed $k$, any sequence $0<p=p(n)\le1$ with $pr(n)\to\infty$ satisfies, with probability tending to one,
$$
(1-o(1))pr(n)\ \le\ r_k(S_n(p))\ \le\ \log_2 I_k(S_n(p))
\ \le\ pr(n)\exp\!\big(O_k([\log(e/p)]^\alpha)\big).
$$
In particular when $p\to0$, both the maximum divided by $r(n)$ and the log-count divided by $r(n)$ are $p^{1+o(1)}$ in probability, with no exceptional interval lengths.

To see this, use the refined first-stage family in the appendix to Pollard's manuscript. At any cutoff $\Lambda\ge\Lambda_0(k)$ it has containers of size at most $2\Lambda r$ and its log size is at most $C_k r\exp(-c_k(\log\Lambda)^{1/\alpha})$. Put $v=\log(e/p)$ and $\Lambda=\exp(A_k v^\alpha)$ with $A_k$ large. Then the log size is at most $pr$. A binomial upper tail and a union bound show that all its intersections have size at most $K\Lambda pr$ with probability tending to one, for an absolute constant $K$ chosen large enough. The lower bound follows by retaining the random part of one fixed extremizer, for example with relative tolerance $(pr)^{-1/4}$. Counting the subsets of the intersections adds at most $pr/\log2$ to the log-count upper bound and gives the displayed result. [Pollard manuscript, appendix](https://github.com/jpollard-cs/open-math-agents/blob/5ee1cc566933deb65ff6418c6d80fdaeab8489d1/research/proof-manuscripts/progression-free-counting.tex)
