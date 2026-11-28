# How much area can an ordered torus construction use?

The signed polygon of CubeJerry and Deldor14 has area $A_*=(17-6\sqrt2)/28=0.304097093777\ldots$. Increasing this area improves the leading term in its construction of three-term-progression-free sets. We obtain the following upper bounds for the indicated classes.

| Hypotheses on the block | Upper bound on its area |
| --- | ---: |
| No upward primary midpoint and horizontal fibres of measure at most one half | $1/3$ |
| Also, in the first quarter of primary heights each fibre, possibly after factoring out a finite period, has zero overlap with its half-turn translate | $5/16=0.3125$ |
| Signed six-width model, with its lower/lower and lower/upper inequalities, any of its four local angular modes at each upper height, and arbitrary upper cutoff | $3893753/12800000=0.304199453125$ |
| Same signed model, with the original angular mode at every upper height | $1556991701307/5120000000000=0.3040999416615234375$ |

In particular the maximum gain available to the original signed-width inequalities, even with arbitrary measurable width functions, is less than $0.000002848$ in area. These bounds concern planar building blocks for lower bounds on $r_3(N)$. The ratio-one asymptotic for $r_3(N)$ remains open. [Earlier signed polygon and its three-parameter optimization](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md) · [Earlier implementation](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell) · [Weighted shell transfer](WeightedTorusShell.md)

## Three heights give the general ceiling

Use normalized Haar measure on the torus. Represent the first coordinate by its unique $s\in[0,1)$ and write $E_s$ for the angular fibre and $h(s)$ for its measure. The upward exclusion means that no progression $x+z=2y$ in the block has $s_y=(s_x+s_z+1)/2$. Assume measurable fibres and a measurable block throughout. Finite unions of the polygons used in these constructions satisfy these conditions.

A bounded angular height with a positive quadratic midpoint cost implies $h(s)\le1/2$. In fact if $E$ has measure $\alpha>1/2$, each $y\in E$ gives $|E\cap(2y-E)|\ge2\alpha-1$. Fix an integer $q\ne0$. For $z=2y-x$ the set of $x$ with $\|q(x-z)\|<\eta$ has measure $2\eta$ for $0<\eta<1/2$. Take $2\eta<2\alpha-1$. Every $y$ then has endpoints in $E$ with cost at least a fixed positive constant under a cost $c\|q(x-z)\|^2$, $c>0$. Taking $y$ arbitrarily close to the supremum of the bounded height contradicts the midpoint inequality. The area argument below needs only the fibre cap.

For $0\le t<1/3$, take the three fibres $X=E_t$, $Z=E_{t+1/3}$, $Y=E_{t+2/3}$. Their heights satisfy $2s_Y-s_X-s_Z=1$, so $X+Z$ is disjoint from the pointwise double $[2]Y=\{2y:y\in Y\}$. Doubling preserves Haar measure under preimages, hence $|[2]Y|\ge|Y|$. For positive-measure endpoint fibres the torus sum theorem gives $|X+Z|\ge\min(1,|X|+|Z|)=|X|+|Z|$. When either fibre has zero measure, the other two each have measure at most $1/2$. Thus
$$h(t)+h(t+1/3)+h(t+2/3)\le1.$$
Integration over the first third gives the first ceiling. The same proof works for angular fibres in any positive-dimensional torus with the stated measure cap. Sumset assertions for general Lebesgue measurable sets can be applied first to compact subsets and then passed to inner measure. [Macbeath, The sum-theorem for the torus](https://doi.org/10.1017/S0305004100028012)

## Half-turn overlaps in the first quarter

For $t\in[0,1/4)$ let $A,B,C,D$ be the fibres at $t,t+1/4,t+1/2,t+3/4$ and use the corresponding lower-case letters for their measures. Three upward exclusions give
$$
(A+A)\cap[2]C=(B+B)\cap[2]D=(A+C)\cap[2]D=\varnothing .
$$
In particular $2b+d\le1$ by the sum theorem and the caps.

Suppose first that $A$ is a nonempty interval of length $a\le1/2$. Apart from endpoints, $C$ lies in two half-turn translates of a single interval of length $1/2-a$, because $[2]C$ avoids $A+A$. If only one of the two pieces of $C$ has positive measure, $a+c\le1/2$ and $b+d\le(1+d)/2\le3/4$. If both pieces have positive measure, adding $A$ to them gives sets in two semicircles with disjoint interiors. The two sums have total measure at least $2a+c$, by the one-dimensional sum inequality on each piece. Since they avoid $[2]D$, this yields $2a+c+d\le1$. Adding $2b+d\le1$ gives $a+b+c+d\le1+c/2\le5/4$. The case $a=0$ follows from $c\le1/2$ and $b+d\le3/4$.

More generally let $A=[n]^{-1}(I)$ for an interval $I$, with any nonzero integer $n$ that can vary with $t$. Then $A+A=[n]^{-1}(I+I)$ and $A+C=[n]^{-1}(I+[n]C)$ for nonempty $I$. Consequently $[2][n]C$ avoids $I+I$ and $[2][n]D$ avoids $I+[n]C$. The measures of the projected $C,D$ are at least $c,d$, so the same two cases give $a+c\le1/2$ or $2a+c+d\le1$. We still use $2b+d\le1$ on the original circle. Endpoint conventions follow by compact interior approximation for the interval sum or by ignoring the finite endpoint differences in the projected bounds. Integrating the four-fibre inequality gives $5/16$. This argument allows the other three fibres to be arbitrary measurable sets.

The interval assumption has a quantitative extension. Put $\gamma=|A\cap(A+1/2)|$, $X=[2]A$, $Y=[2]C$, and $Y_f=[2](C\cap(C+1/2))$. Write $f=|Y_f|$. Counting one or two representatives in each doubling fibre gives $|X|=2a-\gamma$ and $|Y|=2c-f$. The sets $X,Y$ are disjoint since $X\subset A+A$. If $f=0$, their disjointness gives $a+c\le 1/2+\gamma/2$. If $f>0$ and $a>0$, the image of $A+C$ under doubling is $X+Y$, and both representatives of every point in $X+Y_f$ belong to $A+C$. Consequently
$$
|A+C|\ge\tfrac12\bigl(|X+Y|+|X+Y_f|\bigr)
\ge\tfrac12\bigl((2a-\gamma+2c-f)+(2a-\gamma+f)\bigr)
=2a+c-\gamma .
$$
The sum theorem applies without truncating either right side because $|X|+|Y|\le1$ and $Y_f\subset Y$. Combining with $2b+d\le1$ as above gives a pointwise bound $a+b+c+d\le5/4+\gamma/2$ in both cases. For general Lebesgue measurable sets, apply the displayed sum bound to compact subsets approaching $A,C$. When $f>0$ the paired mass remains positive for sufficiently good approximations, since removing measure $e$ from $C$ decreases $|C\cap(C+1/2)|$ by at most $2e$. Thus the bound holds for the inner measure of the sumset. In particular every planar block with the stated upward exclusion and fibre caps satisfies
$$
|T|\le\frac5{16}+\frac12\int_0^{1/4}|E_t\cap(E_t+1/2)|\,dt .
$$
This gives $5/16$ whenever the first-quarter fibres have zero half-turn overlap, including many disconnected fibres. It also holds if at each such height the fibre is a full inverse image of a zero-overlap set under a nonzero integer multiplication. Indeed the full-preimage identities from the interval case work with any set in place of $I$ and transfer the exclusions to the quotient. The dichotomy bounds the original $c,d$ by their projected measures, while $2b+d\le1$ and the caps are used on the original fibres.

## Sampling all heights with one shift

Use the signed widths and normalization of CubeJerry. The lower interval at $s\in(0,1/2)$ is $(-L/2,W/2)$. At upper height $1/2+u$, $0<u<H\le1/2$, the two physical intervals are $(1/4-V/4,1/4+P/4)$ and $(-1/4-M/4,-1/4+U/4)$. All six widths lie in $[-1,1]$. Require $0\le L+W\le1$, $P+V\ge0$, $U+M\ge0$. Write $R=\max(P,U)$ and $S=\max(V,M)$. The assumed upward-exclusion inequalities for the sampled model are
$$
\begin{aligned}
L(a)+L(b)+R(y)&\le1,& W(a)+W(b)+S(y)&\le1,& y&=(a+b)/2,\\
P(b)+2W(a)+2S(y)&\le1,& M(b)+2L(a)+2R(y)&\le1,& y&=1/4+(a+b)/2 .
\end{aligned}
$$
The first line has two lower endpoint heights, and the second uses a lower height $a$ and an upper offset $b$. Enforce each line whenever all three specified heights are in their domains. The four local alternatives of Deldor14 are
$$
P+U+2S\le2,\qquad V+M+2R\le2,\qquad P+M\le0,\qquad U+V\le0.
$$
At least one must hold at every occupied upper height. Each implies $P+U+V+M\le2$ using the width caps. The fixed orientation uses the first alternative everywhere. Widths may jump, and the four-mode bound allows arbitrary switches. The numeric ceilings require the displayed inequalities throughout the upper support, including widths encoding an empty arc. A construction deriving upward exclusion by different angular placements can be tested against the first two, more general bounds.

Fix even $n$, let $\delta=1/(2n)$, and sample both lower heights and upper offsets at $s_i=i\delta+\tau$ for one common $0<\tau<\delta$. At this shift there are $n$ lower nodes and some prefix of $q\le n$ upper nodes. Lower/lower constraints hold whenever $i+j=2l$ with $l<q$. Lower/upper constraints hold whenever $i+j+n=2l$ with $l<q$. These relations hold at the actual sampled heights because the same $\tau$ appears in each coordinate. The objective is
$$
\frac{1}{8n}\left[2\sum_{i<n}(L_i+W_i)+\sum_{i<q}(P_i+U_i+V_i+M_i)\right].
$$
Uniformly averaging this objective over the shift gives exactly the continuous area, including a partially occupied last cell. Finitely many seams, or a fixed null set of heights, do not affect the integration. Pair constraints above apply pointwise on the remaining heights. Merely imposing a pair inequality almost everywhere in the two-dimensional space of independent endpoints would require a separate justification for sampling its diagonal.

For fixed orientation we certify every prefix for $n=128$. For variable orientation we use $n=16$. At each branch in the latter certificate we select a sampled upper node and verify all four possible local modes there. Other nodes retain the common linear relaxation. This argument includes measurable switches within a mesh cell because the branch is chosen at the sampled height. At each leaf the verifier combines rows $Mx\le b$ with nonnegative rational weights $v$. The coordinate caps prove
$$
c^Tx\le b^Tv+\sum_i |c_i-(M^Tv)_i|.
$$
Exact integer arithmetic checks each leaf. Summing the four-mode rows or checking one fixed assignment alone would not cover the full disjunction. The files below independently recompute the two rational ceilings without a numerical optimizer. The Lean file checks the dual inequality and common-shift integration. The concrete lists of rational multipliers are checked in Python. [Fixed-mode checker](widths/verify.py) · [Four-mode checker](widths/verify_modes.py) · [Lean lemmas](WidthAveraging.lean)
