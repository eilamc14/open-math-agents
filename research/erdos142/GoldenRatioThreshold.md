# The sharp growth threshold for splitting and gluing

Let $\varphi=(1+\sqrt5)/2$. Consider nondecreasing functions $f:[0,\infty)\to[0,\infty)$ with $f(0)=0$, $f(1)=1$, and
$$
 f(x+y)\le f(x)+f(y)\le f(x+y+\max(x,y)) \qquad(x,y\ge0).
$$
These are the splitting and gluing inequalities satisfied by the interpolated Roth number, after rescaling. They have an exact threshold:
$$
 \inf_f f(\lambda)>1\ \Longleftrightarrow\ \lambda>\varphi\qquad(\lambda\ge1).
$$
In particular, to prove a uniform growth guarantee for the genuine Roth number at or below this threshold requires another property of progression-free sets.

## Why every larger dilation forces growth

The plateau propagation argument is due to Deldor14. If $f$ is constant at $H$ on $[a,b]$ with $3a/2<b<2a$, it is constant at $H/2$ on $[2a-b,b-a]$. Indeed the trimmed child oscillation bound applies with parent oscillation zero, and the endpoints follow by continuity. At $a/2$ the two inequalities squeeze $2f(a/2)$ between $f(a)$ and $f(b)$. The ratio of the new endpoints is $g(r)=(r-1)/(2-r)$ with $r=b/a$. Start with the subinterval having ratio $\min(\lambda,9/5)$. For $\varphi<r<2$, one has $g(r)>r$. Iterating reaches $9/5$ after finitely many steps: a bounded increasing sequence staying below $9/5$ would converge to a fixed point strictly above $\varphi$. A plateau of ratio at least $9/5$ contains one of ratio exactly $9/5$; its child has ratio four. This contradicts $f(3t)\ge2f(t)$, since splitting implies $f(t)\ge1/\lceil1/t\rceil$ for $0<t\le1$, and monotonicity covers $t\ge1$. [Earlier plateau argument](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md) · [Quantitative propagation](PlateauPropagation.lean)

To see that the gain is uniform in $f$, the normalized class is compact for local uniform convergence. On bounded intervals $f(t)\le\lceil t\rceil$ by splitting, while $0\le f(x+h)-f(x)\le f(h)\le2^{-k}$ whenever $0\le h\le3^{-k}$ by repeated gluing. These give equicontinuity and boundedness. The inequalities and normalizations pass to a limit on compact sets. Thus the infimum at a fixed $\lambda$ is attained, and a value of one would give the excluded plateau.

## A binary construction attaining the threshold

Set $q=\varphi^2$, $c=1/(q-1)$, and define $G(n)$ by reading the binary digits of the nonnegative integer $n$ as coefficients of powers of $q$. Then $G(0)=0$, $2<q<3$, and $q-2=c$. The sequence $G$ is increasing with consecutive gaps at least one: a carry across $k$ trailing ones increases the value by $q^k-c(q^k-1)\ge1$. Binary carries can only increase the sum of digit weights, hence $G(i+j)\ge G(i)+G(j)$.

The estimate in the opposite direction needed for gluing is
$$G(m+n+1)\le2G(m)+G(n)+1\qquad (m\ge n\ge0).$$
Use strong induction on $m$, with $m=0$ immediate. For $m\ge1$, put $M=2^k\le m<2M$ and write $m=M+u$.

- If $n=M+v$, the left side is $q^{k+1}+G(u+v+1)$. The induction hypothesis and $q\le3$ give the bound.
- If $n<M$ and $u+n+1<M$, the left side is $q^k+G(u+n+1)$. Apply the induction hypothesis to $u,n$ in descending order. When $n>u$, the extra term $G(n)-G(u)$ is at most $q^k$ because $n<M$.
- Otherwise $n<M$ and $w=u+n+1-M$ satisfies $0\le w\le u$. The left side is $q^{k+1}+G(w)$. Since $n\ge M-1-u$, complementing the $k$ low binary digits gives
$$
 G(u)+G(n)+1\ge c(q^k-1)+1\ge(q-2)q^k.
$$
Together with $G(w)\le G(u)$ this proves the estimate. [Lean proof of the binary estimate from the digit identities](BinaryCarry.lean)

For $t\ge0$ let $H(t)=\#\{n:G(n)<t\}$. If $i=H(x)$ and $j=H(y)$, then $G(i+j)\ge G(i)+G(j)\ge x+y$, proving $H(x+y)\le H(x)+H(y)$. For $x\ge y>0$, applying the binary estimate to $i-1,j-1$ gives $G(i+j-1)<2x+y+1$, so $H(x)+H(y)\le H(2x+y+1)$.

Define $f_k(t)=2^{-k}H(q^k t)$. The identities $G(2n)=qG(n)$ and $G(2n+1)=qG(n)+1$ give $2H(t)-1\le H(qt)\le2H(t)$. At most one parent has a missing second child, since the $G(n)$ have spacing at least one. Thus $f_k$ converges uniformly to a function $f$ with $|f-f_k|\le2^{-k}$. This limit is continuous: on an interval shorter than $q^{-k}$, the change in $f_k$ is at most $2^{-k}$. The two inequalities for $H$ now pass to $f$; the extra $1$ in the gluing argument becomes $q^{-k}$ and tends to zero.

Finally $G(2^k-1)=c(q^k-1)<cq^k$ while $G(2^k)=q^k$. Consequently $f_k(t)=1$ throughout $[c,1]$ when $k\ge1$. The rescaled function $t\mapsto f(ct)$ is normalized at one and remains constant up to $1/c=\varphi$. This proves attainment. The construction uses a Cantor distribution. Related subadditivity results for the classical Cantor function have been studied separately. [Cantor function background](https://doi.org/10.1016/j.exmath.2005.05.002)

## Adding the finite digit inequalities

Normalized limits of the genuine Roth number also obey $f((2w-1)t)\ge R(w)f(t)$ for each positive integer $w$, by placing copies of a length-$p$ extremizer at the translates $2pj$ for progression-free digits $j\in[0,w)$. The total length is at most $(2w-1)p$. Taking $p=\lfloor nt\rfloor$ and passing to a locally uniform scaling limit gives the stated inequality. At dilation $55/34$, even this stronger system admits a plateau. An explicit piecewise linear profile equals one on $[34,55]$, obeys splitting and gluing, and lies between $t/55$ and $t/16$. To check splitting and gluing, partition by which linear pieces contain the arguments and test each vertex. To check the digit inequality, the envelope suffices whenever $2w-1\ge(55/16)R(w)$. Partitioning into intervals of eight sites handles all $w\ge24$, and the remaining short lengths are covered by exact enumeration, splitting, and rational vertex checks. As before, rescaling puts the left endpoint at one. [Exact profile and verifier](PlateauModel.py)

The two different thresholds distinguish what the methods can establish. With splitting and gluing alone the threshold is exactly $\varphi$. With all the finite digit inequalities added, the infimum of the dilations forcing a uniform gain lies between $55/34$ and $F_{108}/F_{107}$. The lower endpoint follows from the spline. For the upper endpoint the proof uses the 52-step propagation and its single digit inequality at the last scale, directly on a normalized profile. [Growth proof for the actual Roth number](FibonacciGrowth.md)
