# Extending the interval splitting bound for progression-free sets

Write $r_k(n)$ for the maximum number of points in $[1,n]$ avoiding a nonconstant $k$-term arithmetic progression. For every positive integer $m$,
$$
 r_3(62m+73)\le 62r_3(m).
$$
Ordinary splitting gives the same right side at length $62m$. The improvement holds even when $r_3(m+1)>r_3(m)$. More generally, for $t=62^j$ one may extend the interval of length $tm$ by $73(t-1)/61$ sites. These bounds compare the actual extremal numbers at two scales. Their relative improvement in interval length tends to zero as $m$ grows.

## A bound at every integral dilation

Put $b=k-1\ge2$. Write $E_b(t)$ for the smallest sum of a length-$t$ word of nonnegative integers in which no $b$ consecutive blocks of equal positive length have equal sums. Put $E_b(0)=0$. Existence for finite $t$ follows, for example, by taking a strictly increasing word. For $m,t\ge1$,
$$
 r_k(tm+E_b(t))\le t\,r_k(m). \tag{1}
$$

Let $s=r_k(m)$. If there were $ts+1$ points, list that many in increasing order $x_0,\ldots,x_{ts}$. Every $s+1$ consecutive points span at least $m$ in endpoint difference, since otherwise they would fit into $m$ sites. Sample every $s$th point and form the nonnegative excesses
$$
 e_j=x_{(j+1)s}-x_{js}-m\qquad(0\le j<t).
$$
If $b$ adjacent blocks of $d$ excesses had the same sum, the $b+1=k$ sampled endpoints would have equal positive spacings. This contradicts progression-freeness. Summing gives $x_{ts}-x_0\ge tm+E_b(t)$, one more than the available diameter. The link between equal sums and progressions in both ranks and positions is classical. Here sampling at rank spacing $r_k(m)$ transfers that condition to the interval extremum. [Brown, Jungić and Poelstra](https://arxiv.org/abs/1304.1829) · [Lean transfer for three terms](RankExcess.lean)

The excess has an exact interpretation for ordinary progression-free sets with a minimum-gap condition. If $m>E_b(t)$, the minimum diameter of $t+1$ such points with all gaps at least $m$ is **exactly** $tm+E_b(t)$. The same excess argument gives the lower bound. For the reverse bound take the prefix sums $P_i$ of a minimizing word and sites $z_i=im+P_i$. For successive gaps of a putative progression the two prefix increments lie in $[0,E_b(t)]$, so their difference has magnitude less than $m$. Equal spatial gaps must therefore span equal numbers of indices, and their prefix increments must agree. Repeating along the progression produces the forbidden blocks. This sharpness statement requires the minimum-gap condition.

## The constant in the three-term estimate

For $b=2$ abbreviate $E=E_2$. The integer search gives $E(2)=1$, $E(17)=17$, and $E(62)=73$. To verify a proposed total budget, construct the prefix sums $P_0=0,P_1,\ldots,P_t$ in order. At index $j$, exclude every candidate equal to $2P_{j-d}-P_{j-2d}$ for $1\le d\le j/2$. The unfilled word of length $t-j$ costs at least $E(t-j)$, already computed by induction on the target length. Every remaining candidate between $P_{j-1}$ and the budget minus this lower bound is visited until a witness is found. The initial budget can safely start at the maximum of $E(i)+E(t-i)$ over internal splits. Checking adjacent blocks directly in the returned word verifies the upper bound. Lean also verifies the full numerical inequality at multiplier 17 with kernel computation. [Lean certificate](RankExcessCertificate.lean)

A second integer search inserted letters from the right and compared the two block sums directly. Both returned the same minima through length 62. [Reproducible Python search](rank_excess.py)

There is a useful scaling improvement on adding independent blocks. Divide a valid word of length $ut+r$ into $t$ groups of length $u$ and a remainder of length $r$. Each group sum is at least $E_b(u)$. Subtract that constant from the group sums. Any forbidden equal-sum blocks in the resulting word would give forbidden blocks in the original. Consequently
$$
 E_b(ut+r)\ge tE_b(u)+E_b(t)+E_b(r).
$$
Using $u=62$ yields the power-of-62 estimate above. For arbitrary $t\ge1$, expanding in base 62 gives
$$
 61 E(t)\ge73t-409(1+\lfloor\log_{62}t\rfloor).
$$
Indeed $\max_{0\le r<62}(73r-61E(r))=409$. At each division step the remainder costs at most 409 in this inequality. The same computation verifies all 62 remainder costs.

This word argument alone can supply only a bounded number of extra sites per block as $t\to\infty$. Shallit's November 2026 preprint constructs an infinite additive-square-free word on a finite integer alphabet. Its prefixes give $E(t)\le Ct$ for an absolute $C$. In fact superadditivity and the scaling inequality give $\lim_{t\to\infty}E(t)/t=\sup_{u\ge2} E(u)/(u-1)\ge73/61$. For each $u$ iterate along its powers to get the lower bound on the limit, and take large $u$ for the reverse inequality. A stronger gain in (1) would require additional properties of the full set between the sampled ranks. [Shallit's construction](https://arxiv.org/abs/2611.24441)

## Explicit constants for longer progressions

For $1\le t<b^2$ one has $E_b(t)=\lfloor t/b\rfloor$. Each block of $b$ letters costs at least one, since $b$ zeroes are forbidden. For an attaining word put a one at multiples of $b$ and zero elsewhere. A window of length $bd$ has exactly $d$ ones. Here $1\le d<b$, so its sum cannot split equally among $b$ blocks.

At $t=b^2$ the exact value is $b+1$. The scaling inequality supplies the lower bound. In the same word raise the final one to two. A candidate power omitting the final letter is ruled out by the preceding argument. If its blocks have length $d<b$ and it ends at the final letter, its last block has sum two while every other block has sum at most one. For $d=b$ the whole word has sum $b+1$. In particular (1) applies to every $k\ge3$ with these explicit excesses.
