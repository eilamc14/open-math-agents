# A large Fourier coefficient away from small denominators for Roth extremizers

Let $A$ be any largest three-term-progression-free subset of $[n]$, put $\alpha=|A|/n$, and write $j=\lfloor\log_2 n\rfloor$. Fix $\eta>0$. Outside a set of lengths of logarithmic density zero, for every sufficiently large $n$ and every prime $2n<p<4n$, there is a frequency $\xi$ such that
$$
|\widehat{1_A-\alpha 1_{[n]}}(\xi)|\ge\alpha^2/16{,}000{,}000,
\qquad
\left\|d\xi/p\right\|_{\mathbb R/\mathbb Z}>1/(2m)
\quad\left(1\le d\le\frac{j}{(\log j)^{2+\eta}}\right),
$$
where $m=\lfloor n/j^4\rfloor$. We use the Fourier transform on $\mathbb Z/p\mathbb Z$ normalized by $1/p$. Thus the frequency is outside every arc of radius $1/(2dm)$ around a rational with one of the indicated denominators, modulo one. The exceptional lengths depend on $\eta$ and work simultaneously for all extremizers and primes. Roth's Fourier argument forces a large coefficient somewhere. The claim here locates one outside all these arcs using interval extremality at nearby scales. [Zhao's exposition of the Fourier argument](https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec19-21.pdf)

## A finite bound for any three-term-progression-free set

Suppose $A\subseteq[n]$ is three-term-progression-free and $\alpha^2n\ge16$. Put $f=1_A-\alpha 1_{[n]}$ and $g=\alpha1_{[n]}$, viewing both as functions on $\mathbb Z/p\mathbb Z$. Let $1\le m\le n$, $\beta=r_3(m)/m$, $B=\max(\alpha,\beta)$, and $\delta=(\beta-\alpha)_+$. For $1\le d\le n/m$ put $M_d=\{\xi\ne0:\|d\xi/p\|\le1/(2m)\}$. For any set $S$ of these strides,
$$
\sum_{\xi\notin\bigcup_{d\in S} M_d}|\widehat f(\xi)|^3
\ge \alpha^3/8{,}000{,}000
 -4(\pi/2)^3 B\sum_{d\in S}(\delta+2Bmd/p)^2. \tag{1}
$$

Use the normalized progression count $T(h)=p^{-2}\sum_{x,z}h(x)h((x+z)/2)h(z)$. Since $p>2n$, a midpoint congruence in $[n]$ lifts to equality of integers. Thus $T(1_A)=|A|/p^2\le\alpha^3/64$. At least $n^2/2$ ordered pairs in $[n]$ have the same parity, so $T(g)\ge\alpha^3/32$. Fourier inversion expresses the trilinear form as a sum of products at frequencies $\xi,-2\xi,\xi$. Hölder bounds it by the product of the three Fourier $\ell^3$ norms since multiplication by $-2$ permutes the frequencies. By Parseval, $\|\widehat g\|_3^3\le\|\widehat g\|_\infty\|\widehat g\|_2^2\le\alpha^3$. Expanding $T(g+f)$ and writing $X=\|\widehat f\|_3$ yields
$$
\alpha^3/64\le 3\alpha^2 X+3\alpha X^2+X^3.
$$
The right side at $X=\alpha/200$ is too small. This supplies the first term in (1). Also $\widehat f(0)=0$.

For a stride $d$, set $C_d(x)=m^{-1}\sum_{i=0}^{m-1} f(x+id)$. Each lifted window has diameter $(m-1)d\le n$, smaller than the gap between different copies of $[n]$ modulo $p$. Its intersection with $[n]$ therefore occupies consecutive indices, and the indices landing in $A$ form a progression-free subset of a length-$m$ interval. Thus $|C_d|\le B$. In a full window $C_d\le\delta$. An empty window contributes zero. There are at most $2(m-1)d$ boundary starts, as a lifted window with points on both sides of either endpoint must start within $(m-1)d$ of that endpoint. With normalized counting measure and $C_d$ of mean zero, this gives
$$
\|C_d\|_1\le2(\delta+2Bmd/p),\qquad \|C_d\|_2^2\le B\|C_d\|_1 .
$$
At $t=d\xi/p$ in $[-1/2,1/2]$ modulo one, the Fourier multiplier of this window has modulus $|\sin(\pi m t)/(m\sin(\pi t))|$, with value one at zero. On $M_d$ it is at least $2/\pi$. Consequently the cubic mass on $M_d$ is at most $(\pi/2)^3\|\widehat C_d\|_\infty\|\widehat C_d\|_2^2\le4(\pi/2)^3 B(\delta+2Bmd/p)^2$. Summing proves (1), including when arcs overlap. If the remainder is at least $\alpha^3/16{,}000{,}000$, the inequality $\sum |\widehat f|^2=\alpha(1-\alpha)n/p\le\alpha$ forces the coefficient claimed above. Lean checks the finite inequalities for the single-arc cost, a union of overlapping arcs, and the extraction of a coefficient. Fourier inversion, the window estimates and the limiting argument are proved in the text. [Finite Lean inequalities](FourierExcision.lean)

## Removing all the stated denominators at once

Let $F(s)=r_3(s)/s$ and $D(j)=-\log F(2^j)$. Take dyadic groups $J\le j<2J$. Put $a=2^{j-\lceil6\log_2(2J)\rceil}$, $b=2^{j+1+\lceil2\log_2(2J)\rceil}$, and $u_J=(\log J)^{1+\eta/4}/\sqrt J$, ignoring bounded $J$. The sum over $j$ of $\log(F(a)/F(b))$ is $O(\sqrt J\log J)$. Indeed $D$ increases by interval bisection, $D(3J)=O(\sqrt J)$ by Behrend, and each increment is counted $O(\log J)$ times. At most $O(J/(\log J)^{\eta/4})$ exponents have loss exceeding $u_J$. Their integer dyadic intervals have harmonic mass $o(J)$ per group, hence $o(\log X)$ in total through $X$. [Finite sliding-window estimates](GeometricScales.lean)

If $n$ lies in a remaining interval and $A$ is an extremizer, then $\alpha=F(n)$ and $\beta=F(m)$. Covering a length-$s$ interval with intervals of length $v$ gives $F(s)\le(1+v/s)F(v)$. In particular
$$
\beta/\alpha\le (1+a/m)(1+n/b)F(a)/F(b)=1+O(u_J),
$$
since $a/m+n/b=O(J^{-2})$. Behrend also gives $\alpha^2 n\ge16$ eventually. For all the stated strides, $md/p=O(j^{-3})$. Their total cost in (1) is $O(\alpha^3/(\log J)^{\eta/2})$, leaving the required cubic mass. The argument supplies a constraint on possible interval extremizers without determining their size.

As a numerical cross-check, the script exhausts the 707 progression-free sets for lengths one through ten and tests the identities on the ternary-digit example at length 59,049. The transform checks use floating point. [Reproduction script](check_minor_arcs.py)
