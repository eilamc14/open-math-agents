# A balanced Fourier coefficient at every sufficiently large interval length

Let $A$ attain $r_3(n)$, the largest size of a subset of $I=[1,n]$ with no nonconstant three-term arithmetic progression. Let $\alpha=|A|/n$, take any prime $2n<p<4n$, and view $I$ inside $G=\mathbb Z/p\mathbb Z$. Use the Fourier transform normalized by $1/p$ and write $|y|_p$ for the distance of an integer to the nearest multiple of $p$.

Put $B=(\log p)^4$ and $Q=\operatorname{lcm}(1,\ldots,D)$ for a positive integer $D\le\log p$. There are absolute constants $K,c'>0$ such that whenever $n$ is sufficiently large and $\alpha^3p\ge K(QB)^2$, some frequency $\xi$ satisfies
$$
 |d\xi|_p>B\quad (1\le d\le D),\qquad
 \left|\widehat{1_A-\alpha 1_I}(\xi)\right|
 \ge \frac{c'\alpha^3}{(QB)^2}.
$$

For example, take $D=\lfloor\sqrt{\log p}\rfloor$. Behrend's lower bound gives $\alpha\ge\exp(-O(\sqrt{\log p}))$. The elementary Chebyshev bound $\log Q=O(D)$ then gives a balanced coefficient of size at least $\exp(-O(\sqrt{\log p}))$ at **every** sufficiently large length, outside all the indicated arcs. The [regular-scale result](MinorArcSpectrum.md) gives a stronger amplitude in terms of density on a set of lengths of logarithmic density one. Neither estimate determines the size of the extremizer. [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331)

## A cyclic estimate for bounded weights

Let $0\le f\le1$ on $G$ have mean $a>0$ and support containing only constant three-term progressions. For any stride $q\ne0$ in $G$ and real $1\le M\le p$, put $c=e^{-3}$ and $C=48\pi^2$. If $c^2a^3M^2\ge32Cp$, there is a frequency with
$$
 \|q\xi/p\|_{\mathbb R/\mathbb Z}>1/M,\qquad
 |\widehat f(\xi)|\ge \frac{c^2}{32C}a^3(M/p)^2.
$$

Choose $H=\lfloor caM^2/(4Cp)\rfloor$. The hypothesis makes the quantity inside the floor at least two, so $caM^2/(8Cp)\le H\le caM^2/(4Cp)<p/2$. Let $\rho=H/(H+1)$. Take an integer-valued random variable $J$ of law proportional to $\rho^{|j|}$ and put $g(x)=\mathbb E f(x-Jq)$. Translating the mass function by $r$ lowers every weight by at most a factor $\rho^{|r|}$. Thus $g(x+rq)\ge e^{-|r|/H}g(x)$. Let $T(u)=\mathbb E_{x,d} u(x)u(x+d)u(x+2d)$. For $|r|\le H$ the product with $d=rq$ is at least $c g(x)^3$. These steps are distinct. Jensen's inequality gives $T(g)\ge ca^3 H/p$, whereas $T(f)=\mathbb E f^3/p\le a/p$.

The multiplier $v(\xi)=\mathbb E\cos(2\pi Jq\xi/p)$ is real with $|v|\le1$. The second moment $\mathbb E J^2=2H(H+1)\le4H^2$ and $1-\cos t\le t^2/2$ give
$$
 |1-v(\xi)^2v(-2\xi)|\le C(H/M)^2
 \quad\text{when }\|q\xi/p\|\le1/M.
$$
In detail, the left side is at most $2|1-v(\xi)|+|1-v(-2\xi)|$, and doubling at most doubles the distance to an integer. Fourier inversion gives $T(f)=\sum_\xi\widehat f(\xi)^2\widehat f(-2\xi)$. Across all frequencies the sum of the absolute cubic terms is at most $a^2$ because $\|\widehat f\|_\infty\le a$ and $\sum|\widehat f|^2\le a$. On the complement of the arc it is at most $aS$, where $S$ is the largest $|\widehat f(\xi)|$ there (zero for an empty complement). Indeed one can take out one copy of $|\widehat f(\xi)|$ and apply Cauchy–Schwarz, since $-2$ permutes $G$. In the difference $T(g)-T(f)$ the multiplier costs at most two on that complement. Consequently
$$
 ca^3H/p \le a/p+C a^2 (H/M)^2+2aS .
$$
Each of the first two terms is at most one quarter of the left side by the lower and upper bounds on $H$, respectively. Substitution yields the claimed lower bound on $S$. The [Lean lemma](MinorArcBalance.lean) checks this last real-variable optimization. The smoothing and Fourier arguments are given above.

## Removing the contribution from the interval endpoints

Put $s=\lfloor n/12\rfloor$. Two copies of a progression-free subset of $[1,s]$ in $[1,s]$ and $[2s+1,3s]$ have a progression-free union, since a crossing gap exceeds the full span of either copy. Iterating gives $r_3(n)\ge4r_3(s)$. The first and last $s$ sites each hold at most $r_3(s)$ points of $A$. Thus its middle contains at least half of $A$.

Put $L=\lceil30\log p\rceil$, $h=\lfloor s/(4L)\rfloor$, $h_0=\lfloor s/8\rfloor$ and $t=Lh+h_0$. Define $w$ by averaging $1_{[1+t,n-t]}$ under $L$ successive independent uniform shifts in $[-h,h]$ and one in $[-h_0,h_0]$. Since $2t\le 3s/4$, the plateau covers the middle. This function lies in $[0,1]$, is supported on $I$, and equals one on $[s+1,n-s]$. Each narrow shift multiplier has modulus at most $\min(1,p/(2(2h+1)|v|_p))$ at $v\ne0$, by the geometric sum formula. For $|v|_p>B/(2D)$ this is $O(LD/B)\le1/2$ for all sufficiently large $p$, uniformly in the stated range of $D$. In particular,
$$
 \sum_{|v|_p>B/(2D)}|\widehat w(v)|\le p2^{-L}<p^{-10},\qquad
 \sum_v |\widehat w(v)|\ll1 .
$$
For the second estimate the normalized interval transform is at most $1/(2|v|_p)$ off zero. The broad box contributes another factor $O(1/|v|_p)$ since $h_0\gg p$. Summing $O(1/|v|_p^2)$ and including the zero mode gives the absolute bound.

Apply the cyclic estimate to $f=w1_A$, $q=Q\bmod p$ and $M=p/(2QB)$. There are no new progressions modulo $p$ since $p>2n$. Its mean satisfies $a\ge|A|/(2p)\ge\alpha/8$. The hypothesis with a sufficiently large absolute $K$ ensures the cyclic estimate applies. It yields $\zeta$ with $|Q\zeta|_p>2QB$ and $|\widehat f(\zeta)|\gg\alpha^3/(QB)^2$. For each $d\le D$ divisibility gives $|Q\zeta|_p\le(Q/d)|d\zeta|_p$, so $|d\zeta|_p>2B$.

Set $b=1_A-\alpha1_I$. Since $wb=f-\alpha w$ and $|\zeta|_p>2B$, the preceding tail bound gives $|\widehat{wb}(\zeta)|\ge|\widehat f(\zeta)|-p^{-10}$. In the convolution $\widehat{wb}(\zeta)=\sum_v\widehat w(v)\widehat b(\zeta-v)$ the terms with $|v|_p>B/(2D)$ cost at most another $p^{-10}$, using $\|\widehat b\|_\infty\le1$. Every remaining $\xi=\zeta-v$ has $|d\xi|_p\ge|d\zeta|_p-d|v|_p>B$ for every $d\le D$. Divide by $\sum|\widehat w|\ll1$ to extract the required coefficient. The assumed size condition gives $\alpha^3/(QB)^2\ge K/p$, so both tail errors are absorbed.
