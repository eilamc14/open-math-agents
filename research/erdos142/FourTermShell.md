# A deterministic CRT construction for the four-term progression-free bound

Let $r_4(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ containing no nonconstant four-term arithmetic progression. There is an absolute constant $c>0$ such that, for all sufficiently large $N$,
$$
r_4(N)\ge cN(\log N)^{1/4}
   \exp\!\left(-2\sqrt{2\log(9/5)\log N}\right).
$$
All logarithms are natural. The leading constant multiplying $\sqrt{\log N}$ is $2.1684771890\ldots$. For comparison, the weighted three-term construction gives $2.1821166249\ldots$ when applied to four terms using $r_4(N)\ge r_3(N)$. The gain comes from using the two endpoints and the two interior terms together. This is a one-sided bound for fixed progression length four. [Three-term benchmark](WeightedTorusShell.md) · [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290) · [O’Bryant’s progression-free lower bounds](https://arxiv.org/abs/0811.3057)

## Prior construction and formalization

PABixn reported this support and the displayed four-term bound, including its logarithmic factor, in Left to Solve root note **#55348**. Their support $[1/9,4/9)\cup[2/3,8/9)$ agrees with the translate $T+2/3$ up to endpoints. MattGaiser subsequently reported a complete Lean verification of the asymptotic in order-of-magnitude board note **#87143**, with the declarations `E142.four_ball_r_bound` and `four_positive_quarter_lower`. This note gives an independent elementary height proof and an executable deterministic CRT realization of that previously reported rate. [Root problem](https://lefttosolve.com/p/Erdos142.erdos_142) · [Order-of-magnitude board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta)

## The two intervals

On the unit circle $\mathbb R/\mathbb Z$ use representatives in $[0,1)$. Take the open arcs $I=(0,2/9)$ and $J=(4/9,7/9)$, so $T=I\cup J$ has measure $5/9$. Give a point $x$ of $I$ height $F(x)=x^2$ and a point of $J$ height $F(x)=(x-1/2)^2-2$. Write $\|t\|$ for distance to the nearest integer. If $x_i=x_0+id\pmod1$ belongs to $T$ for $0\le i\le3$, then
$$
F(x_0)+F(x_3)-F(x_1)-F(x_2)\ge \|2d\|^2. \tag{1}
$$

Reverse the progression if needed so $0<d\le1/2$; a zero step gives equality. If all points are on the same arc then each representative increment is $d$, since $1-d$ exceeds both arc lengths. For an ordinary progression $v_i=v_0+is$, direct expansion gives $v_0^2+v_3^2-v_1^2-v_2^2=4s^2$. This proves (1) for these two patterns.

For a mixed progression each move between arcs has to cross one of the two gaps of length $2/9$, so $d>2/9$. There can be no consecutive points in $I$, and there can be no three consecutive points in $J$ since $2d>1/3$. If the only point of $I$ is interior, there is both a consecutive $JJ$ pair and a $JIJ$ triple. The pair requires $d<1/3$. The two $J$ points of the triple have representative difference $2d-1$ since $J$ to $I$ uses $d-1$ and $I$ to $J$ uses $d$. They are more than $1/3$ apart, impossible. This leaves exactly three possible mixed patterns.

For $IJIJ$ or $JIJI$, subtract $1/2$ from each $J$ representative. The folded coordinates are an ordinary progression of step $d-1/2$, and the two constant offsets in (1) cancel. The defect is $4(d-1/2)^2\ge\|2d\|^2$. In $IJJI$ the offsets contribute $+4$. The two middle folded squares are each less than $1$, while the two endpoint squares are nonnegative. This gives more than enough for (1). The argument works at $d=1/2$, when the right side vanishes. [Lean arc inequality](four_term/FourArc.lean)

## From a circle to an integer set

On $T^m$ take the sum of the $m$ heights. Under the uniform probability measure on $T^m$ it has variance $O(m)$, since the coordinates are independent and the single height is bounded. By Chebyshev's inequality a bounded multiple of $\sqrt m$ about the mean captures at least half the mass. For $0<w\le\sqrt m$, partitioning that interval gives a shell of width $w$ and ambient Haar measure at least $c_1(5/9)^m w/\sqrt m$.

For four points in the shell the sum of the endpoint heights minus the sum of the interior heights is at most $2w$. Thus (1) forces the doubled step into the projection of an $m$-dimensional Euclidean ball of radius $\sqrt{2w}$. The measure of its projection is bounded by its Euclidean volume, at most $(Cw/m)^{m/2}$ by the ball volume formula. Choose $w=c_2 m N^{-2/m}$ with a small absolute $c_2$. Each $2jv$ for random uniform $v$ on the $m$-torus and fixed $1\le j<N$ is Haar-uniform. A union bound gives a direction $v$ for which no such multiple enters the ball. Some translate $u$ places at least $c_1N(5/9)^m w/\sqrt m$ of the points $u+nv$, $1\le n\le N$, in the shell. Their indices contain no four-term progression.

Taking $m$ nearest to $\sqrt{2\log N/\log(9/5)}$ gives $w\le\sqrt m$ for large $N$. The resulting count is at least a constant times $N(5/9)^m\sqrt m\, N^{-2/m}$. If $a=\log(9/5)$, the rounding error satisfies
$$
am+2\log(N)/m-2\sqrt{2a\log N}
=a\bigl(m-\sqrt{2\log N/a}\bigr)^2/m.
$$
This proves the displayed lower bound.

## A deterministic integer construction

The same lower bound is realized by an algorithm using $N\exp(O(\sqrt{\log N}))$ bit operations. The following finite construction keeps all height and progression checks in integer arithmetic. In the same dimension $m$, put $Q=\lceil N^{1/m}\rceil$. Choose distinct odd primes $q_i$ between $16Q$ and $32Q$. The prime number theorem gives more than $m$ such primes for all sufficiently large $N$. Their product $P$ is at least $16^mN$ and at most $N\exp(O(m))$.

Choose units $\gamma_i\bmod q_i$ so that every $1\le d<N$ has
$$
\sum_i t_i(d)^2>m,\qquad t_i(d)=\text{centered representative of }2\gamma_i d\pmod {q_i}. \tag{2}
$$
To prove the choice exists, independently randomize the units. Fix a nonzero integer vector $t$ of squared norm at most $m$. For primes at its zero entries, their product $P_0$ must divide $d$, leaving at most $(N-1)/P_0$ choices. For each nonzero entry the chance of a match is at most $1/(q_i-1)$, since $q_i>2\sqrt m$. The expected count of matching differences is at most $N/\prod_i(q_i-1)$. The zero vector cannot match since $P>N$. There are at most $8^m$ candidate vectors, because $\sum|t_i|\le m$, and signs and stars-and-bars give at most $2^m\binom{2m}{m}$ choices. The expected total count is less than one.

The method of conditional expectations chooses the units deterministically. For each candidate short vector, the already chosen units prescribe one congruence for $d$ at every fixed coordinate. Add zero congruences at unchosen zero coordinates. At each unchosen nonzero coordinate require $q_i\nmid d$ and multiply by $1/(q_i-1)$. Inclusion–exclusion counts the admissible $d\in[1,N-1]$: each term is a single Chinese remainder class counted by floor division. Try all units for the next coordinate and take the one minimizing the conditional expectation. The final count is an integer strictly below one. Common denominators have $O(\log N)$ bits. With $m$ chosen above, enumerating short vectors, inclusion–exclusion subsets and candidate units takes $\exp(O(m))\operatorname{polylog}(N)$ bit operations.

For a residue $z$ with $z/q_i\in T$, its integer height is $4q_i^2F(z/q_i)$. This is $4z^2$ on the low arc and $(2z-q_i)^2-8q_i^2$ on the high arc. Run the single index $n$ through a full period $P$ with $z_i=\gamma_i n\bmod q_i$. By the Chinese remainder theorem these are independent uniform residues. Their joint chance of hitting all arcs is at least $(5/9-O(1/Q))^m\gg(5/9)^m$. Conditional on this event they remain independent, and the total integer height has variance $O(mQ^4)$. A Chebyshev window of length $O(Q^2\sqrt m)$ captures at least half the conditional mass. Some bin of width $m$ in the fixed integer binning therefore has unconditional density $\gg(5/9)^m\sqrt m/Q^2$.

Four indices at common difference $1\le d<N$ in the same bin contradict (2). Indeed their integer height defect is at least $4\sum_i t_i(d)^2$ and at most $2m$. Scanning all $P$ residues finds a most populated bin. A sliding length-$N$ window in the periodic bin then finds an interval attaining at least its global density, and translation gives the desired subset of $[1,N]$. These scans cost $N\exp(O(m))$ bit operations. [Lean integer heights and shell summation](four_term/FourShell.lean)

The accompanying program implements this deterministic construction. It saves work on small instances by choosing primes just large enough that $\prod(q_i-1)>N$ times the actual number of nonzero short vectors. For the chosen asymptotic dimension the primes still have size $O(Q)$ by the same prime-counting estimate, and $P>N$. For example, run the following command from the workspace root. [Python construction](four_term/construct.py)

```sh
.venv/bin/python research/erdos142/four_term/construct.py 1024 3
```

Lean 4.33.1 checks the one-dimensional geometry, the integer height formulas and the finite shell summation. The existence, counting, complexity and optimization arguments above are written proofs. The bound does not give a matching upper estimate or an asymptotic equivalent for $r_4(N)$.
