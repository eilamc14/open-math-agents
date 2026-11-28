# Growth of the progression-free maximum in moving intervals of scales

Fix $k\ge3$, let $R(n)=r_k(n)$, and put $\alpha=1/\lceil\log_2 k\rceil$. All unmarked logarithms are natural. For real $X\ge1, Y\ge2, 1\le T\le Y$,
$$
 \frac{1}{\log Y}
 \sum_{X\le n<XY}\frac{1}{n}
 \sup_{1\le t\le T}
 \left|\frac{R(\lfloor tn\rfloor)}{tR(n)}-1\right|
 \ll_k \frac{1+\log T}{(\log Y)^{1-\alpha}}.                 \tag{1}
$$
In particular, if $\log T=o((\log Y)^{1-\alpha})$, the relative error tends to zero in harmonic mean, uniformly in the starting length $X$. For $k=3$ this allows $\log T=o(\sqrt{\log Y})$. The left side compares growth at different lengths and retains the unknown factor $R(n)$.

## Density loss at every starting length

For integers $s,h\ge1$ the product estimate is
$$
 R(s)R(h)\le2R(sh).
$$
One proof takes extremizers in $[0,h-1]$ and $[0,s-1]$ and maps pairs to $a+2hb$. If these values form a progression, the second differences of the low digits are multiples of $2h$ of absolute value at most $2h-2$, hence zero. Both digit sequences are arithmetic. Any nonconstant one contradicts progression-freeness, after reversal if needed. The image lies in an interval of length at most $2hs$, which splits into two intervals of length $hs$. The project Lean proof uses the equivalent separated-digit construction with radix $2h+1$ and the smaller extremizer as high digit. A supermultiplicative estimate up to a constant is classical. [Lean product proof](BlockProduct.lean) · [Morris, Ortega and Rué, Lemma 5.1 and its attribution to Ruzsa](https://arxiv.org/html/2607.17746v1#S5)

Write $f(n)=R(n)/n, d_j=f(2^j), D_j=-\log d_j$. Splitting intervals in half shows that $D_j$ is nondecreasing. The product estimate bounds the density lost under any dilation $s$ by $\log 2-\log f(s)$. In particular, with a constant depending only on $k$,
$$
 0\le D_{a+b}-D_a\le C_k(1+b)^\alpha \qquad(a,b\ge0).       \tag{2}
$$
The upper bound follows from O’Bryant’s lower bound for $R(2^b)$, enlarging the constant at bounded $b$. With the Behrend exponent $1/2$, the project Lean proof gives the explicit bound $\log 2+4\sqrt{b\log q}$ for the relative loss from $h$ to $q^b h$, for all integers $q\ge2$ and $h\ge1$. It also checks the resulting count of windows with prescribed loss. [O’Bryant’s construction](https://arxiv.org/abs/0811.3057) · [Lean relative-loss and window bounds](UniformGeometricScales.lean)

The translated-window estimate at powers of a fixed integer and a three-term prefix comparison appear in witeg4’s event contribution, building on sturdy4days. We use the product bound at arbitrary base lengths. The binary remainder estimate below controls the total interpolation error over all integer lengths. [witeg4’s translated-window proof and credits](https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/RankinWindows.md)

## Passing from powers of two to every integer

Put $e_j=\sup_{2^j\le n<2^{j+1}}|\log f(n)-\log d_j|$. The following bound avoids a logarithmic factor from trimming the ends of each scale window. For all integers $A\ge0, J\ge1$,
$$
    \sum_{j=A}^{A+J-1}e_j\ll_k J^\alpha .                      \tag{3}
$$
Indeed, every integer $0\le v<2^{j+1}$ is a sum of distinct powers of two. Split its interval accordingly. Since $d_i\ge d_j$ for $i\le j$,
$$
 R(v)\le v d_j+2^j E_j,\qquad E_j=\sum_{\ell=1}^j2^{-\ell}(d_{j-\ell}-d_j).
$$
For $2^j\le n<2^{j+1}$, apply this once with $v=n$ and once with $v=2^{j+1}-n$. The latter interval together with the first covers $2^{j+1}$ sites. Consequently
$$
 n d_j-2^{j+1}(d_j-d_{j+1})-2^j E_j\le R(n)\le n d_j+2^j E_j .
$$
Also $f(n)/d_j\ge1/2$ by monotonicity of $R$. Taking logarithms, using $1-e^{-x}\le x$ and $e^x-1\le xe^x$ for $x\ge0$, gives
$$
 e_j\ll (D_{j+1}-D_j)
 +\sum_{\ell=1}^j2^{-\ell}\exp(C_k(1+\ell)^\alpha)(D_j-D_{j-\ell}).
$$
Sum over the $J$ consecutive indices. The first term telescopes. For fixed $\ell$, each one-step loss in the second term occurs at most $\ell$ times, and its full index range has length at most $J+\ell$. By (2) this contributes at most $C_k\ell(1+J+\ell)^\alpha$ before multiplication by the weight. Since $\alpha<1$, the weights decay exponentially for large $\ell$, proving (3).

## Moving harmonic average

The interval $[X,XY)$ meets at most $J=\lceil\log_2 Y\rceil+2$ consecutive dyadic shells, each of harmonic mass at most one. If $n$ belongs to shell $j$ and $1\le t\le T$, then $m=\lfloor tn\rfloor$ belongs to a shell with index in $[j,j+w]$, where $w=\lceil\log_2 T\rceil+1$. Thus
$$
 \left|\log \frac{R(m)}{tR(n)}\right|
 \le e_j+\max_{0\le i\le w}e_{j+i}+D_{j+w}-D_j+1/n.
$$
Here $1\le tn/m<1+1/m\le1+1/n$. Subadditivity gives $R(m)/(tR(n))\le\lceil t\rceil/t\le2$, so the absolute relative error is at most twice its absolute logarithm. Replace the maximum by a sum and use (3) on each translated range. Each one-step loss in the $w$-step differences occurs at most $w$ times, so their total is at most $C_k w(1+J+w)^\alpha$ by (2). The rounding term costs at most $\sum_{n\ge1}n^{-2}$. Since $w=O(J)$, division by $\log Y$ proves (1).

## Recovering the loss of density from all dilations up to two

The estimate retains more information when $T=2$. For integers $1\le X<Z$, put
$$
 L=\log\frac{Z/R(Z)}{X/R(X)},\qquad
 B=\sum_{X\le n<Z}\frac1n\sup_{1\le t\le2}
       \left|\frac{R(\lfloor tn\rfloor)}{tR(n)}-1\right|.
$$
Then
$$
     1+B\asymp 1+\max(0,L).                                     \tag{4}
$$
Absolute comparison constants suffice for every $k\ge3$. In particular, an improvement in the order of the cumulative error $B$ starting at $X=1$ would give the corresponding improvement in the logarithm of the inverse extremal density.

For the upper bound, sum the proof of (3) more precisely. The sum of the lag-$\ell$ terms over $A\le j<A+J$ before applying their weight is at most
$$
 \ell\bigl(D_{A+J}-D_A+D_A-D_{\max(0,A-\ell)}\bigr).
$$
The final difference is at most $\log 2+4\sqrt{\ell\log 2}$ by the factor-two product and Behrend. This same absolute square-root bound controls the exponential in the lag weights. Summing the exponentially decaying weights gives $\sum e_j\ll1+D_{A+J}-D_A$. The moving-average proof now needs only a fixed number of neighboring shells since $T=2$. The first shell starts at the power of two just below or equal to $X$, and the last relevant exponent is within a fixed number of dyadic steps of $Z$. Monotonicity and interval splitting compare the inverse densities anywhere within a factor two in length up to an absolute factor two for integer endpoints. This gives $B\ll1+\max(0,L)$.

For the reverse bound, write $g(x)=\log(x/R(\lfloor x\rfloor))$ for $x\ge1$. A change of variable gives
$$
 \int_X^Z (g(2x)-g(x))\frac{dx}{x}
  =\int_Z^{2Z}g(x)\frac{dx}{x}-\int_X^{2X}g(x)\frac{dx}{x}
  =(\log 2)L+O(1).
$$
The last equality uses $|g(x)-g(V)|\le\log2$ on $[V,2V]$ for integer $V\ge1$, by monotonicity and splitting. Replacing the integral on the left by a sum gives the signed identity
$$
 \sum_{X\le n<Z}\frac1n\log\frac{2R(n)}{R(2n)}
       =(\log 2)L+O(1).                                         \tag{5}
$$
Indeed replacing $\log(1+1/n)$ by $1/n$ costs $O(\sum n^{-2})$, since each discrete log ratio lies in $[0,\log2]$. The change of denominator from $R(2n)$ to $R(2n+1)$ on half of each unit interval costs in total at most
$$
 \sum_{n\ge1}\frac{\log R(2n+2)-\log R(2n)}{n}\ll1.
$$
Partial summation gives convergence with an absolute bound since $1\le R(2n)\le 2n$. Finally $1/2\le R(2n)/(2R(n))\le1$, so its negative logarithm is at most twice its relative shortfall. Taking $t=2$ in $B$ gives (4). The signed identity alone uses only monotonicity, splitting, and the trivial cardinality bound.

## A consequence for individual extremizers

Let $A$ be a nonempty progression-free set in $[1,2^J h]$. Pick a point of $A$ uniformly and record which of the $2^J$ intervals of length $h$ contains it. The distribution $P$ on intervals satisfies $P(I)\le R(h)/|A|$. Its relative entropy against the uniform distribution is therefore at most
$$
 \log\frac{2^J R(h)}{R(2^J h)}+\log\frac{R(2^J h)}{|A|}.
$$
By the entropy chain rule this relative entropy equals the sum, over the $J$ binary subdivision levels, of the mean of $\log 2-H_2(p)$ over occupied parent intervals. The parent weights are their proportions of $A$, $p$ is the left child's share, and $H_2(p)=-p\log p-(1-p)\log(1-p)$. Equivalently the identity follows by telescoping the log probabilities along the path to each leaf.

For an extremizer the sum is $O_k((1+J)^\alpha)$, uniformly in $h$. Since $\log2-H_2(p)\ge 2(p-1/2)^2$, the mean squared imbalance over a uniformly chosen depth and a mass-weighted parent is $O_k(J^{\alpha-1})$. At $h=1$ the entropy deficit of the leaves is exactly $\log(2^J/R(2^J))$. This identifies where an improvement of the total entropy bound would have to strengthen the known numerical lower bound.

The moving harmonic average and the entropy argument above are written proofs. The linked Lean files verify the multiplicative inequality, the explicit square-root loss bound and its exceptional-window consequence, and the binary-expansion upper bound for subadditive functions.
