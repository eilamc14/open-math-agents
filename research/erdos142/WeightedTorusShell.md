# A weighted shell bound for three-term progression-free sets

Let $r_3(N)$ be the largest cardinality of a subset of $[1,N]$ containing no nonconstant three-term arithmetic progression. Define
$$
h=\sqrt2/3,\quad b=1/(2h),\quad R=2(1+h)/7,\quad G=R/2,\quad
V=(3-4h)/7,\quad J=(10h-4)/7,\quad U=(J+V)/2.
$$
Put $A=(17-6\sqrt2)/28$, $B=V/2-bJ^2/4$, and $\beta=1/4-B/(2A)=0.12365946\ldots$. There is an absolute $c>0$ such that for all sufficiently large $N$,
$$
r_3(N)\ge cN(\log N)^\beta\exp\{-2\sqrt{\log(1/A)\log N}\}.
$$

Deldor14's deterministic bound has the same exponential term and logarithmic power $-1/4$. Our existence proof uses extra angular curvature on a fraction $1-B/A$ of two-dimensional blocks. The power improves by $0.37365946\ldots$. The leading constant $2.18211662\ldots$ and the polygon are earlier collaborators' work. This gives a one-sided estimate for the three-term case of Erdős #142. The full argument below is a written proof. [CubeJerry's signed geometry](https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md) · [Deldor14's deterministic construction](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290)

## The polygon and its exceptional area

Use coordinates $(s,t)$ on the two-torus with $0\le s<1$ and $-1/2\le t<1/2$. Write $r(s)=b(1-R)s$ and $l(s)=1/2-bR+bRs$. The lower band has $0<s<1/2$ and $-\min(l(s),1/2-r(s))<t<r(s)$. The upper band has $s=1/2+u$ with $0<u<R$. Set $f=b(U-u)_+$, $g=b(G-u)_+$, $v=(b/2)(V-u)_+$. The upper positive arc is $(r(u),1/2-l(u)-\max(f,v))$ and the negative arc is $(r(u)-1/2+g,-l(u)-v)$. The factor $1/2$ in $v$ is present in the exact implementation. It matters for both the polygon area and the angular estimate. The deterministic manuscript's displayed definition omits it. [Exact polygon implementation](https://github.com/Deldor14/open-math-agents/blob/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell/verifica_parametro.py#L48-L93)

The polygon has area $A$. On $0<u<V$ the two arcs' total length is $1/2-(b/2)(J-u)_+$. Indeed their lengths sum to $2b(R-u)-g-v-\max(f,v)$, $2bR-bG-bV=1/2$, and $f-v=(b/2)(J-u)$ when $u<U$ (when $u\ge U$, $f=0$). Integration gives this strip area $B$. Define $a(s)=\max(1/2-s,0)+\max(s-1/2-V,0)$, the distance to the closed exceptional height interval. It is convex, 1-Lipschitz, at most 1, and positive on the complementary fraction $\theta=1-B/A$.

Use Deldor14's trimmed region $T$ for $m$ blocks, with $\varepsilon=1/(128m)$. Trim each angular arc by $\varepsilon$ at both ends, omit $|s-1/2|\le\varepsilon$, and discard empty intervals. Also omit the finitely many horizontal lines at polygon breakpoints, which have zero area. The lost area is $O(\varepsilon)$ and $|T|^m\gg A^m$. For the lower and upper bands respectively put $e=t$ and $e=2t-\operatorname{sign}(t)/2$. Always $|e|\le1/2$. Write $\Delta H=H(x)+H(z)-2H(y)$ for a torus progression $x,y,z$, $d=|s_x-s_z|$ and $q=\|2(t_x-t_z)\|_{\mathbb R/\mathbb Z}$. We use two results from the exact polygon analysis. First, $s_y=(s_x+s_z)/2$ or $s_y=(s_x+s_z)/2-1/2$. Second, with $K=(1024m)^2$, $F_0=Ks^2+(1+e)^2$ satisfies $\Delta F_0\ge c_0(Kd^2+q^2)$ for an absolute $c_0>0$. The primary estimate uses ordinary real $d$. For an ordinary midpoint with $d<\varepsilon$ trimming allows transporting the endpoint angles to the middle fibre, where $2e_y\le e_x+e_z$. For larger $d$ or a downward carry the primary square pays the bounded angular loss. [Base energy and geometric verification](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell)

## Where extra curvature survives

At an ordinary primary midpoint in the lower band with both endpoints lower, $2t_y=t_x+t_z$. The lower polygon is convex and each horizontal fibre has length at most $1/2$, so the ordinary average and $t_y$ lie in the same open fibre and their difference is a multiple of $1/2$. If the endpoints belong to different primary bands, $a(s_y)\le d/2$ by the seam at $s=1/2$.

Suppose all three points are upper and the primary midpoint is ordinary. For endpoints with the same angular sign, $e_y-(e_x+e_z)/2$ is an integer in $(-1,1)$ and hence zero. For mixed signs the difference is a half-integer in $(-1,1)$. A positive difference forces
$$
2b(R-u_y)-2v(u_y)-g(u_-) > 1/2,
$$
where $u_-$ is the negative endpoint's upper-band height. To see this, the two lower bounds for $e$ are $2r-1/2$ and $2r-1/2+2g$ and the common upper bound is $1/2-2l-2v$. Use $r(u_x)+r(u_z)=2r(u_y)$ and $1/2-l(u)-r(u)=b(R-u)$. On aligning the heights one has the exact identity
$$
2b(R-u)-2v(u)-g(u)=1/2-b(u-V)_+-b(u-G)_+.
$$
Since $g$ is $b$-Lipschitz, a positive difference forces $(u_y-V)_+\le |u_--u_y|=d/2$. Consequently at every ordinary primary midpoint either $2e_y\le e_x+e_z$ or $a(s_y)\le d/2$.

Use $D=3/2-e\in[1,2]$ and $P=a(s)^2/D$. At an ordered ordinary midpoint, $D_y\ge(D_x+D_z)/2$ and $a_y\le(a_x+a_z)/2$. Therefore
$$
\Delta P\ge \frac{D_xD_z}{D_x+D_z}
       (a_x/D_x-a_z/D_z)^2\ge\tfrac12(a_x/D_x-a_z/D_z)^2 .
$$
This is the elementary quadratic perspective identity. At an unordered ordinary midpoint, $a_y\le d/2$ and the sum of the two endpoint perspectives already dominates the squared ratio difference times $1/2$. Subtracting $2P_y$ costs at most $d^2/2$. At a downward primary carry all quantities are bounded, and $\Delta s=1$ covers a fixed error. The 1-Lipschitz bound on $a$ and $1\le D\le2$ also give $a_x|D_x-D_z|\le2d+4|a_x/D_x-a_z/D_z|$.

Thus for fixed, sufficiently large absolute constants $C,L$ the bounded-by-$O(K)$ height
$$
F=CF_0+K(P+Ls)
$$
satisfies
$$
\Delta F\gg K d^2+q^2+K a(s_x)^2 q^2 .
$$
For endpoints in one band, $q\le2|e_x-e_z|$ on the lower band and $q\le |e_x-e_z|$ on the upper. For mixed endpoints $a(s_x)\le d$ since their heights straddle $1/2$, and $q\le1/2$. These facts give the last term even for a mixed pair. [Lean perspective identity and metric estimate](TorusPerspective.lean) · [Lean block energy estimate](StrongTorusPotential.lean) · [Lean carry calculations](StrongTorusCarry.lean)

## Shell selection and the integer set

Draw $m$ independent blocks uniformly from $T$. For an active block ($a>0$) record $j=\lceil\log_2(1/a)\rceil$, and distinguish inactive blocks by a separate symbol. The active probability is $\theta+O(1/m)$. The probability of $0<a<2^{-j}$ is $O(2^{-j})$ uniformly in $m$, since this restricts $s$ to two thin strips and vertical fibre lengths are bounded. Thus the expected sum of the active labels is $O(m)$. The number of active coordinates has variance at most $m$, and the sum of $F$ has variance $O(mK^2)$. Chebyshev's inequality and Markov's inequality, with sufficiently large fixed constants, give simultaneously on a subset of measure $\gg A^m$ at least $\theta m-O(\sqrt m)$ active blocks, label sum at most $C_1m$, and total height in a fixed interval of length $O(K\sqrt m)$ about its expectation.

Partition this interval into subintervals of width $w\le K\sqrt m$. Some shell $S$ consisting only of the selected typical points has measure $\gg A^m w/(K\sqrt m)$. If $x,y,z\in S$ form a progression then $\sum\Delta F\le2w$. The image of the endpoint difference under the torus map $(s,t)\mapsto(s,2t)$ blockwise lies in an ellipsoid modulo the integer lattice. Use nearest real representatives, weakening $d$ to circular distance. For the first coordinate the axis weight is $\sqrt K$. For the second take weight $1$ if inactive and $\max(1,\sqrt K\,2^{-j})$ if active. The sum of squared weighted coordinates is $O(w)$. For $k$ active coordinates the determinant of the diagonal scaling is at least $K^{(m+k)/2}2^{-\sum j}$. Projection from Euclidean space to the torus never increases volume. The Euclidean ball in dimension $2m$ has volume $\pi^m/m!$ at unit radius. Hence the Haar measure of this ellipsoid is at most
$$
(C_2w/m)^m K^{-(m+k)/2}2^{\sum j}.
$$
The number of allowed assignments is at most $2^m\binom{\lceil C_1m\rceil+m}{m}=\exp(O(m))$. Also $K^{O(\sqrt m)}=\exp(O(m))$. The union of all the ellipsoids therefore has measure at most $(C_3 w/m)^mK^{-(1+\theta)m/2}$. Choose $w=c_1m K^{(1+\theta)/2} N^{-1/m}$ with sufficiently small absolute $c_1$, so the union has measure at most $1/(2N)$. In the dimension chosen below $w\le K\sqrt m$.

For a uniform torus direction $v$, the doubled-secondary image of $d'v$ is Haar-uniform for each integer $1\le d'<N$. A union bound gives a direction for which none belongs to the union. For an independent uniform translate $u_0$, the expected number of indices $i\in[1,N]$ with $u_0+iv\in S$ is $N|S|$. Some translate attains at least that number. Any nonconstant progression of indices would yield the forbidden doubled-secondary endpoint difference, so the indices selected are progression-free. In particular
$$
r_3(N)\gg N A^m\,m^{\theta-1/2}N^{-1/m}.
$$
Here $K$ is a fixed constant times $m^2$. Choose $m$ nearest to $\sqrt{\log N/\log(1/A)}$. Writing $a_0=\log(1/A)$ gives $a_0m+\log N/m=2\sqrt{a_0\log N}+a_0(m-\sqrt{\log N/a_0})^2/m$. The claimed power is $\theta/2-1/4$.

The proof supplies an existence bound. Deldor14's deterministic running-time estimate belongs to their algorithm. The weighted union and shell selection above do not establish the same running time.
