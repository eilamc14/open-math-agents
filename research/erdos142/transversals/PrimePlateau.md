# An exact plateau below the prime square

Write $r_p(N)$ for the largest size of a subset of $[0,N)$ that contains no arithmetic progression of $p$ distinct integers. All logarithms below are natural.

**Theorem.** Fix $0<c<1/2$. For every sufficiently large prime $p$ and every integer $0\le t\le c\sqrt p/\log p$,
$$
r_p\bigl(p(p-1)+t\bigr)=(p-1)^2.
$$
Equivalently, the minimum number of holes that meet every such progression is $p-1+t$. Taking $t=3$ proves Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi for all sufficiently large primes. Their conjecture asks for every prime above three. The threshold for sufficiently large primes is unspecified here. [Original conjecture, §4](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

## A construction and the row count

Put $N=p(p-1)+t$ and write each site as $ip+b$, with $0\le b<p$. There are $p-1$ full rows followed by $t$ sites of a final row. Delete column $p-1$ in every full row and all $t$ tail sites. Any progression of step less than $p$ visits every column. Any progression of step $p$ reaches the tail. Larger steps cannot fit since $t<p$. This gives $p-1+t$ holes. When $t=0$, disjoint full rows give the matching lower bound.

For $t\ge1$ suppose $S$ meets every progression and has at most $p+t-2$ points. Each full row needs at least one point. The excess above one per row, counting every tail point as excess, is at most $t-1$. Therefore there are at most $t$ runs of consecutive full rows containing exactly one point per row. All points in rows containing two or more, together with all tail points, number at most $2(t-1)$.

## Long runs lie in columns

Fix $\delta>0$ with $(1+\delta)c<1/2$ and put $H=\lceil(1+\delta)\sqrt p\rceil$. On a run of $L\ge H$ singleton rows the points form an arithmetic progression. This follows directly from Korsky's affine-rigidity lemma. To apply the lemma exactly as stated, add every site from $N$ to $p^2-1$ as a hole. The extended set hits every progression in $[0,p^2)$. Its last row contains at least two holes for large $p$, so each run under consideration persists. Also $H$ exceeds the lemma's logarithmic threshold. An alternative proof at the required length is given below. [Korsky, Lemma 2.2](https://arxiv.org/html/2606.01780v2#S2)

Consecutive holes in the run have gap at most $p$, since otherwise $p$ consecutive intact sites lie between them. Their common step $g$ therefore satisfies $1\le g\le p$. Over the run, the column falls by $p-g$ at each transition, so $(L-1)(p-g)\le p-1$. If $g<p$, the first $pg$ sites of the interval contain a $p$-term progression in every residue modulo $g$. All $L$ holes of the run share one residue, and the other $g-1$ each need a hole. Thus
$$
L\le p+t-1-g\le t-1+\frac{p-1}{L-1}.
$$
This is impossible for $L\ge(1+\delta)\sqrt p$ and $t=o(\sqrt p)$, uniformly in the stated range. Hence $g=p$ and the whole run lies in a single column.

At most $t(H-1)+2(t-1)$ holes lie outside the long runs. This is at most $((1+\delta)c+o(1))p/\log p$. There is at least one long run for sufficiently large $p$, because the full rows require at least $p-1$ holes.

## The long runs use the same column

Take any two consecutive long runs, the left one in column $A$ and the right one in column $B$. Between them lie $\ell$ full rows with $\ell+e$ holes, where $0\le e\le t-1$. Let $L$ be the smaller of the two run lengths. In what follows the gap can be longer than either run.

For each $j=e+1,\ldots,L$, set $d=\ell+j$. Then $d<p$ since the two runs and the gap fit among $p-1$ rows. Each window consisting of all $\ell$ gap rows, $a$ rows on the left and $j-a$ rows on the right has $pd$ consecutive sites. For every $0\le a\le j$, its holes have to represent all $d$ residues modulo $d$, one for each disjoint $p$-term progression of step $d$.

Work modulo $d$. Subtract the site in column $A$ of the first gap row (or first right row if the gap is empty) and multiply by the inverse of $p$. When $d=1$ the conclusion below is automatic. Let $\beta$ be the representative in $[0,d)$ of $(B-A)/p$ modulo $d$. In these coordinates the left rows give residues in $[d-a,d)$ and the right rows give residues in $[\ell+\beta,d-a+\beta)$ reduced modulo $d$.

Each integer $x$ in $[0,\min(d,\ell+\beta))$ is absent from both outside lists for some choice of $a$. If $x<\ell$, take $a=j$. The right list is empty and the left starts at $\ell$. Otherwise take $a=d-x-1$. The left list starts at $x+1$. The right list consists of integers strictly above $x$ and at most $x+\beta<x+d$, so none is congruent to $x$. For this choice of window, the gap must supply $x$. Consequently its $\ell+e$ holes must supply all $\min(d,\ell+\beta)$ residues. As $d>\ell+e$, this implies $\beta\le e$. [Lean proof of the window choice](../ColumnBridge.lean)

Write $K=B-A$. For every one of these $L-e$ consecutive moduli, some $i\in\{0,\ldots,e\}$ satisfies $d\mid K-ip$. It follows that their least common multiple divides
$$
P=\prod_{i=0}^e(K-ip).
$$
Any interval of $L-e$ consecutive positive integers contains a multiple of every positive integer up to $L-e$. Therefore, if $P\ne0$,
$$
\log\operatorname{lcm}(1,\ldots,L-e)\le\log |P|\le t\log((t+1)p).
$$
By the prime number theorem the left side is $(1+o(1))(L-e)$, at least $(1+\delta-o(1))\sqrt p$. The right side is at most $(3c/2+o(1))\sqrt p$. Since $c<1/2$, these inequalities contradict one another. Thus $P=0$. The columns differ by strictly less than $p$, so $K=ip$ forces $K=0$. Applying this to adjacent long runs puts them all in one column $b$.

## A missing column site requires many holes

Some site $x$ of column $b$ is intact. If $b<t$, the column has $p$ sites and the other $t-1$ step-$p$ progressions need separate holes. If $b\ge t$, the column has $p-1$ sites and all $t$ step-$p$ progressions need separate holes. In either case, removing the entire column would require at least $p+t-1$ holes.

For each prime $p^{2/3}<q<p$, the residue class of $x$ modulo $q$ has at least $p$ sites since $N\ge pq$. Choose $p$ consecutive sites of this residue class that contain $x$. Their columns modulo $p$ are all distinct. As $x$ is intact, a hole $y$ hitting this progression lies outside column $b$ and satisfies $q\mid |y-x|$. Each such $y$ can serve at most two of the primes, since the product of three exceeds $p^2>|y-x|$. The prime number theorem now requires at least $(1/2-o(1))p/\log p$ holes outside $b$. The long runs left room for at most $((1+\delta)c+o(1))p/\log p$ such holes. Our choice of $\delta$ gives the contradiction. [Lean proof of the progression through a prescribed site](../PrimeDirection.lean)

The lower and upper bounds on the hole count agree. At the previous length the construction uses one fewer hole, so the mixed van der Waerden threshold is $w_2(p;p+t-1)=p(p-1)+t$ for $t\ge1$ in the stated range.

## An alternative derivation of local affinity

Here is a proof at the square-root length used above. It uses the prime number theorem and the finite-difference divisibility argument in Korsky's proof. Write $b_0,\ldots,b_{L-1}$ for the column indices in a singleton run. They are nonincreasing. Inside any $q$ consecutive rows with $q\le L$, the $q$ holes represent every residue modulo $q$. Comparing overlapping windows gives $b_{i+q}\equiv b_i\pmod q$ whenever both sides exist, because the row locations differ by $pq$.

Let $\Delta$ be forward difference and put $u_m=\Delta^m b_0$. For every prime $q\le m<L$, the identity $\Delta^q b_i\equiv b_{i+q}-b_i\pmod q$ shows $q\mid u_m$ after taking further differences. Also $|u_m|\le 2^m p$. The product of the primes up to $m$ has logarithm $(1+o(1))m$. Consequently $u_m=0$ whenever $10\log p\le m<L$, for sufficiently large $p$. Newton's forward formula now interpolates the run by the polynomial $F(z)=\sum_{m<L} u_m\binom{z}{m}$ of degree $D\le10\log p$. A constant run already has the desired form.

If $D\ge3$, take $h=\lfloor(L-1)/D\rfloor$. Its $D$th difference with stride $h$ at zero is $h^D u_D$ by its leading coefficient. The difference has absolute value at most $2^D p$ since all sampled values are column indices. This gives $(h/2)^D\le p$, impossible since $h\gg_\delta\sqrt p/\log p$ and $D\ge3$. If $D=2$, its nonzero constant second difference $u_2$ is even by the residue calculation for $q=2$. The $L-1$ first differences all have the same weak sign. Their absolute values form a nonnegative arithmetic progression of step magnitude at least two, so their sum is at least $(L-1)(L-2)>p-1$ for large $p$. This contradicts the total column drop. Only degrees zero and one remain, which proves affinity.

For a coarser cutoff the distance between any two indices divides the difference between the corresponding column decrements, by subtracting two overlapping-window congruences. Their total is at most $p-1$. The project-local Lean proof shows directly that $20\lceil\sqrt p\rceil$ such decrements must be constant. The theorem above is a written proof; the Lean lemmas certify individual arithmetic steps. [Lean rigidity lemma](../ColumnRigidity.lean)
