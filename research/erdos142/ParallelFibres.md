# Parallel edges improve the three-term progression-free lower bound

Let \(r_3(N)\) be the largest size of a subset of \(\{1,\ldots,N\}\) containing no nonconstant three-term arithmetic progression. For some absolute \(c>0\) and all sufficiently large \(N\),
\[
r_3(N)\ \ge\ cN(\log N)^{\,\beta}
 \exp\!\left(-2\sqrt{\log(1/A)\log N}\right),\qquad
A=\frac{17-6\sqrt2}{28},\quad
\beta=\frac14-\frac{B_0}{2A}=0.1706764818636\ldots,
\quad B_0=\frac{9\sqrt2-8}{98}.
\]
The exponential constant comes from the signed polygon of CubeJerry and Deldor14. Changing two pairs of angular edges increases the logarithmic power of our previous bound by \((1/2-\sqrt2/3)/(2A)=0.0470170215\ldots\). This is a one-sided estimate for the unrestricted integer problem. [Earlier weighted-shell argument and original polygon sources](WeightedTorusShell.md) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## Moving the edges

Use the parameters, coordinates \((s,t)\), and intervals of the signed polygon in the earlier argument. Here \(s\) is the primary coordinate, \(t\) the angular coordinate, and the upper band has \(s=1/2+u\). In that notation \(b=3/(2\sqrt2)\), \(J=(10\sqrt2/3-4)/7\), \(V=(3-4\sqrt2/3)/7\), and \(U=(J+V)/2\).

Keep the old fibres except on \(J<u<V\). There, set \(\eta(u)=(b/2)\min(u-J,V-u)\). Increase the right endpoint of each angular interval by \(\eta\). On \(J<u<U\) increase the left endpoint of the negative interval by \(2\eta\). On \(U<u<V\) increase the left endpoint of the positive interval by \(2\eta\). Omit the finitely many primary knot lines. This preserves the total length of the two intervals at each height; on the changed slices it is \(1/2\).

Fold the upper angles by putting \(p=t\) on the positive branch and \(p=t+1/2\) on the negative branch. Within each changed cell the two folded left edges are parallel and the two folded right edges coincide. Write \(L_+(u),L_-(u),H(u)\) for these edges. For opposite-sign endpoints with primary offsets \(x,z\) and ordinary primary midpoint \(y=(x+z)/2\), parallelism gives
\[
2H(y)-L_+(x)-L_-(z)
 =2H(y)-L_+(y)-L_-(y)=1/2 .
\]
For points in the open intervals, \(2p_y-p_x-p_z\) is strictly less than \(1/2\). Its possible values are half-integers with odd numerator, so it cannot be positive. For same-sign endpoints it is an integer strictly between \(-1\) and \(1\), hence zero. This is where changing the slopes helps even though the displayed inequality is saturated.

The accompanying checker verifies the following geometric facts in \(\mathbb Q(\sqrt2)\).

* The 12 open polygons have total area \(A\). The two newly ordered strips have combined area \((V-J)/2=1/2-\sqrt2/3\). The remaining exceptional strip \(0<u<J\) has area \(B_0=J/2-bJ^2/4\).
* Every torus progression in the polygon has \(s_x+s_z-2s_y\in\{0,1\}\). For an upward carry, a lifted midpoint lies in \((P_i+P_j+(1,k))/2\) with \(k\in\{-1,0,1\}\). Clipping these hulls against every possible centre polygon leaves zero area in all cases. An intersection of two interiors would have positive area.
* Define \(e=t\) below the primary seam and \(e=2p-1/2\) above it, so \(|e|\le1/2\). On every equal-primary fibre, \(2e_y\le e_x+e_z\). For an ordinary primary midpoint the same inequality holds whenever all three primary coordinates are in one **good** cell. These are all lower cells and all upper cells except \(0<u<J\). For upper mixed signs the angular bound is affine in the two endpoint heights for each choice of centre branch, so checking the four corners of the height rectangle suffices. In a lower cell, convexity and the half-width cap force the angular midpoint to be ordinary.

[Exact polygon checker](parallel_fibres.py) · [Lean lemmas for the parallel edges and exponent gain](ParallelFibres.lean)

## A height for the changed polygon

For \(m\) blocks put \(\varepsilon=1/(128m)\) and \(K=C_0\varepsilon^{-2}\) with a sufficiently large absolute \(C_0\). Omit an \(\varepsilon\)-neighbourhood of every primary knot and trim each angular interval inward at both ends by \(C_1\varepsilon\), with \(C_1\) larger than every absolute edge slope plus one. The resulting region \(T\) has \(|T|=A-O(1/m)\). Write \(d=|s_x-s_z|\), \(q=\|2(t_x-t_z)\|_{\mathbb R/\mathbb Z}\), and \(\Delta F=F(x)+F(z)-2F(y)\).

The base height \(F_0=Ks^2+(1+e)^2\) satisfies \(\Delta F_0\gg Kd^2+q^2\). At an ordinary primary midpoint with \(d<\varepsilon\), the endpoints lie in the centre's primary cell. Their angular coordinates still lie in the corresponding untrimmed intervals on the centre fibre by the slope bound and the angular trim. The equal-height angular inequality and the increasing square \((1+e)^2\) therefore give angular defect at least \((e_x-e_z)^2/2\), which controls \(q^2\). At an ordinary midpoint with \(d\ge\varepsilon\), a fixed fraction of \(Kd^2/2\) pays the bounded angular loss and \(q^2\). At a downward carry, \(\Delta s^2=d^2/2+2s_y+1/2\), giving the same estimate.

On each good primary interval \((l,r)\) put \(a(s)=(s-l)(r-s)\). Put \(a=0\) elsewhere. This continuous function is 1-Lipschitz, and \(a(s)+s^2\) is convex: the derivative increases across each boundary and is nondecreasing in each cell. At an ordinary midpoint \(a_y\le(a_x+a_z)/2+d^2/4\). If the angular inequality fails and \(y\) belongs to a good cell, at least one endpoint is outside the cell. Then \(a_y\le\operatorname{dist}(s_y,\{l,r\})\le d/2\). The same bound holds wherever \(a_y=0\).

Set \(D=3/2-e\in[1,2]\) and \(P=a^2/D\). At an ordered ordinary midpoint \(D_y\ge(D_x+D_z)/2\). The quadratic perspective identity gives
\[
\Delta P\ge \tfrac12(a_x/D_x-a_z/D_z)^2-O(d^2);
\]
the \(O(d^2)\) error comes from the numerator bound and \(0\le a\le1\). At an unordered ordinary midpoint \(a_y\le d/2\) gives the same estimate by retaining the two endpoint squares. At a downward carry the terms are bounded and \(\Delta s=1\). Finally \(a_x|D_x-D_z|\le 2d+4|a_x/D_x-a_z/D_z|\). Within a common primary band \(q\le 2|e_x-e_z|\), and for mixed bands \(a_x\le d\). Thus one can choose fixed constants \(C,L>0\) for which
\[
F=CF_0+K(P+Ls),\qquad
\Delta F\gg Kd^2+q^2+K a(s_x)^2 q^2,\qquad |F|\ll K .
\]
[Lean checks for the perspective estimates](StrongTorusPotential.lean) · [Ratio-to-metric estimate](TorusPerspective.lean)

## Selecting integers

The uniform active fraction on \(T\), where \(a>0\), is \(\theta+O(1/m)\) with \(\theta=1-B_0/A\). Within each of the finitely many good cells, \(a(s)\ge(r-l)\operatorname{dist}(s,\{l,r\})/2\). Thus the probability of \(0<a<2^{-j}\) is \(O(2^{-j})\), uniformly in \(m\). In \(T^m\) a set of measure \(\gg A^m\) simultaneously has at least \(\theta m-O(\sqrt m)\) active blocks, total active labels \(\sum\lceil\log_2(1/a)\rceil=O(m)\), and total height in an interval of length \(O(K\sqrt m)\). This follows from independence, Chebyshev's inequality for the count and height, and Markov's inequality for the labels. Pigeonholing total heights gives a shell of width \(w\) and measure \(\gg A^m w/(K\sqrt m)\) for \(0<w\le K\sqrt m\).

The block energy restricts the doubled-angular endpoint differences of any progression in this shell to a union of ellipsoids. The primary axis weights are \(\sqrt K\); an active angular axis has weight at least \(\max(1,\sqrt K\,2^{-j})\). The determinant of these weights is at least \(K^{(1+\theta)m/2}\exp(-O(m))\), using \(K=O(m^2)\). There are at most \(\exp(O(m))\) label lists by the bound on their sum. The \(2m\)-dimensional ball volume therefore bounds the union's Haar measure by \((C_2w/m)^m K^{-(1+\theta)m/2}\).

Choose \(w=c_2m K^{(1+\theta)/2}N^{-1/m}\). A random torus direction avoids this union at every nonzero positive integer multiple below \(N\) with positive probability, since the blockwise doubled-angular map preserves Haar measure. A random translate of the orbit then puts at least \(N\) times the shell measure of the first \(N\) indices in the shell for some choice of translate. These indices form a progression-free set. Its size is \(\gg N A^m m^{\theta-1/2}N^{-1/m}\). Taking \(m\) nearest to \(\sqrt{\log N/\log(1/A)}\) gives the stated bound; at this choice \(w\le K\sqrt m\) for large \(N\).
