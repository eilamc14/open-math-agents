# A uniform growth bound below the golden ratio

Let $R(n)=r_3(n)$ and let $F_0=0,F_1=1$ be the Fibonacci sequence. Put $D=F_{107}$ and $B=F_{108}$. For every integer $n\ge10^{47}$,
$$
 R(\lfloor Bn/D\rfloor)\ \ge\ (1+10^{-131})R(n).
$$
Deldor14 previously proved the existence of a positive gain at $F_{172}/F_{171}$. A contemporaneous effective estimate gives gain $10^{-145}$ at $F_{114}/F_{113}$ for $n\ge3\cdot10^{290}$. The estimate here uses a smaller dilation, a larger gain, and a smaller starting length. All three dilations are extremely close to the golden ratio. The full asymptotic formula for $R(n)$ remains open. [Earlier proof](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md) · [Contemporaneous effective estimate](https://github.com/Deldor14/open-math-agents/tree/8b2ecb2e8caaeb2ad66d5b5f363761002a9cb967/research/erdos142-parity/effective-growth)

## How small growth propagates to a shorter interval

Let $f$ be any nondecreasing function on the nonnegative reals satisfying
$$f(u+v)\le f(u)+f(v)\le f(u+v+\max(u,v)).$$
We will use $f(t)=\widehat R(nt/D)$, where $\widehat R$ linearly interpolates the integer values of $R$. Splitting an interval gives the first inequality for integer lengths. For the second, separate optimal sets of integer lengths $i,j\ge1$ by $\max(i,j)-1$ empty sites. The one-site saving lets both inequalities pass to the interpolant by rounding in opposite directions. The same argument applies at every real scale. [Interpolation argument and Lean proof at rational scales](DoublingGrowth.lean)

For $0<a<b\le2a$ write $L=2a-b$, $U=b-a$ and $d=f(b)-f(a)$. Suppose $L\le z\le U$ and $0\le h\le\min(z-L,(U-z)/2)$. Splitting $a=z+(a-z)$ gives $f(a)\le f(z)+f(a-z)$. Gluing $z+h$ to $a-z$ gives $f(z+h)+f(a-z)\le f(b)$, since $a+h+\max(z+h,a-z)\le b$. Subtracting yields
$$f(z+h)-f(z)\le d.$$

If $U-L\le2^k\eta$ and $L+\eta\le U-\eta$, the oscillation on $[L+\eta,U-\eta]$ is at most $(2k+2)d$. To see this, split the interval at $c=(2L+U)/3$ if it contains $c$. Below $c$, repeatedly double the distance from $L$, clipping the last step to the desired endpoint. Here $z-L\le(U-z)/2$. Above $c$, repeatedly halve the distance to $U$, again clipping the last step. Here $(U-z)/2\le z-L$. Each part takes at most $k+1$ steps, since its distance from the corresponding outer endpoint ranges between $\eta$ and $2^k\eta$. Monotonicity bounds any subinterval by this same oscillation. [Lean propagation lemmas](PlateauPropagation.lean)

## Fifty-two nested intervals

Fix $s=52$, $u_0=0$ and $v_0=D/10^{47}$. For each step put $h_i=(u_i+v_i)/16$ and set
$$
u_{i+1}=2u_i+v_i+h_i,\qquad v_{i+1}=u_i+v_i+h_i .
$$
For $0\le i\le s$ let $a_i=F_{107-2i}+u_i$ and $b_i=F_{108-2i}-v_i$. Write $H_i=f(a_i)$ and $d_i=f(b_i)-f(a_i)$. Fibonacci subtraction gives
$$
a_{i+1}=2a_i-b_i+h_i,\qquad b_{i+1}=b_i-a_i-h_i .
$$
The checker also verifies $a_{i+1}\le a_i/2\le b_{i+1}$ at each of the 52 steps. It applies the geometric walk above with the actual endpoints, counting $k_i$ steps. Each step is separately checked to have positive length and to satisfy both inequalities in the short-step bound. Thus $d_{i+1}\le k_id_i$. Also $f(a_i/2)\ge H_i/2$ by splitting, so $H_{i+1}\ge H_i/2-d_{i+1}$. With $P=\prod_{i<s}k_i$, each $d_j\le P d_0$ since every $k_i\ge1$. Summing the recurrence yields $H_s\ge 2^{-s}H_0-2P d_0$.

## A finite progression-free set at the last scale

There is a three-term-progression-free set of size $A=4\,530\,983\,496\,035\,328>2^{52}$ in an interval of $w=2\,567\,924\,327\,426\,946\,269\,954$ sites. Here is the construction and its check.

Use twelve digits, with side lengths 32 in nine coordinates and 35 in three. For a side of length $l$, use digits $0,\ldots,l-1$ and radix $2l-1$. The largest mixed-radix code is $(\prod(2l-1)-1)/2$, and a midpoint relation forces a midpoint relation coordinate by coordinate. For each digit let $t$ be the digit minus $\lfloor l/2\rfloor$, let $m=\max(t,-1-t)$, and sum $t(t+1)/2=m(m+1)/2$ across coordinates to obtain $Q$.

Retain all points with $Q=525$. On $Q=526$ use these three restrictions, with coordinates numbered from zero:

- Every magnitude $m_i$ differs from 1.
- The sum $\sum i\lfloor m_i/2\rfloor$ is 1 modulo 3.
- For $i<j$ with $i\equiv j\pmod 3$, exclude $m_i-m_j=2$.

In a nonconstant digit progression $y-d,y,y+d$, the second difference of $Q$ is $\sum d_i^2$. The center must lie in the lower layer. If this sum is one, the low endpoint and center have equal triangular values in their only changing coordinate. Their centered digits are $-1,0$ in some order, and the upper endpoint has magnitude one. If the sum is two, both endpoints are in the upper layer and exactly two coordinates change by a unit. Equality of the two endpoint norms forces the two center magnitudes to coincide. If the common magnitude is zero, one of the changing magnitudes at an endpoint is one. Otherwise the two upper endpoints exchange the same two magnitudes, which differ by two. For indices in different classes modulo three this changes the required color. For indices in the same class the last restriction excludes one of the endpoints.

Integer convolution of the digit counts gives $4\,287\,575\,964\,070\,400$ lower points and $243\,407\,531\,964\,928$ retained upper points. The checker includes the digit multiplicities for both even and odd side lengths. [Exact digit and scale checker](fibonacci_growth.py)

## Returning to the integer lengths

For integer $p\ge1$, put copies of an optimal set of length $p$ at the translates $2p d$, where $d$ ranges over the finite progression-free set just constructed in $[0,w)$. In a midpoint equation the second difference of the low digits has absolute value less than $2p$, so it is zero and the high digits also form a midpoint. This proves $R(2wp)\ge A R(p)$.

At $p=\lceil na_s/D\rceil$, the exact check gives $1-2wa_s/D>0$ and $10^{47}(1-2wa_s/D)\ge2w$. Hence $2wp\le n$ and $H_s\le R(p)\le R(n)/A$. By the initial choices $H_0=R(n)$ and $n b_0/D=Bn/D-n/10^{47}\le Bn/D-1$, giving $f(b_0)\le R(\lfloor Bn/D\rfloor)$. Combining these inequalities yields
$$
 R(\lfloor Bn/D\rfloor)-R(n)\ \ge\ d_0\ \ge\
 \frac{2^{-52}-1/A}{2P}\,R(n)\ >\ 10^{-131}R(n).
$$
The last comparison uses integers only. The propagation and interpolation lemmas are Lean-checked. The finite construction, the numerical inequalities, and their assembly are given above with a reproducible integer checker.
