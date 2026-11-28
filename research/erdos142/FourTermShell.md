# A deterministic CRT construction for the four-term progression-free bound

Let $r_4(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ containing no nonconstant four-term arithmetic progression. There is an absolute constant $c>0$ such that, for all sufficiently large $N$,
$$
r_4(N)\ge cN(\log N)^{1/4}
   \exp\!\left(-2\sqrt{2\log(9/5)\log N}\right).
$$
All logarithms are natural. The leading constant multiplying $\sqrt{\log N}$ is $2.1684771890\ldots$. For comparison, the weighted three-term construction gives $2.1821166249\ldots$ when applied to four terms using $r_4(N)\ge r_3(N)$. The gain comes from using the two endpoints and the two interior terms together. This is a one-sided bound for fixed progression length four. [Three-term benchmark](WeightedTorusShell.md) · [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290) · [O’Bryant’s progression-free lower bounds](https://arxiv.org/abs/0811.3057)

## Prior construction and formalization

PABixn reported this support and the displayed four-term bound, including its logarithmic factor, in Left to Solve root note **#55348**. Their support $[1/9,4/9)\cup[2/3,8/9)$ agrees with the translate $T+2/3$ up to endpoints. MattGaiser subsequently reported a complete Lean verification of the asymptotic in order-of-magnitude board note **#87143**, with the declarations `E142.four_ball_r_bound` and `four_positive_quarter_lower`. This note gives an independent elementary height proof and a deterministic CRT algorithm that lists a set attaining that rate in time proportional to its output size up to powers of $\log N$. Deldor14 previously used conditional expectations for a related three-term construction. [Three-term algorithm](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell) [Root problem](https://lefttosolve.com/p/Erdos142.erdos_142) · [Order-of-magnitude board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta)

## The two intervals

On the unit circle $\mathbb R/\mathbb Z$ use representatives in $[0,1)$. Take the open arcs $I=(0,2/9)$ and $J=(4/9,7/9)$, so $T=I\cup J$ has measure $5/9$. Give a point $x$ of $I$ height $F(x)=x^2$ and a point of $J$ height $F(x)=(x-1/2)^2-2$. Write $\|t\|$ for distance to the nearest integer. If $x_i=x_0+id\pmod1$ belongs to $T$ for $0\le i\le3$, then
$$
F(x_0)+F(x_3)-F(x_1)-F(x_2)\ge \|2d\|^2. \tag{1}
$$

Reverse the progression if needed so $0<d\le1/2$; a zero step gives equality. If all points are on the same arc then each representative increment is $d$, since $1-d$ exceeds both arc lengths. For an ordinary progression $v_i=v_0+is$, direct expansion gives $v_0^2+v_3^2-v_1^2-v_2^2=4s^2$. This proves (1) for these two patterns.

For a mixed progression each move between arcs has to cross one of the two gaps of length $2/9$, so $d>2/9$. There can be no consecutive points in $I$, and there can be no three consecutive points in $J$ since $2d>1/3$. If the only point of $I$ is interior, there is both a consecutive $JJ$ pair and a $JIJ$ triple. The pair requires $d<1/3$. The two $J$ points of the triple have representative difference $2d-1$ since $J$ to $I$ uses $d-1$ and $I$ to $J$ uses $d$. They are more than $1/3$ apart, impossible. This leaves exactly three possible mixed patterns.

For $IJIJ$ or $JIJI$, subtract $1/2$ from each $J$ representative. The folded coordinates are an ordinary progression of step $d-1/2$, and the two constant offsets in (1) cancel. The defect is $4(d-1/2)^2\ge\|2d\|^2$. In $IJJI$ the offsets contribute $+4$. The two middle folded squares are each less than $1$, while the two endpoint squares are nonnegative. This gives more than enough for (1). The argument works at $d=1/2$, when the right side vanishes. [Lean arc inequality](four_term/FourArc.lean)

## Why the support stops at five ninths for a scalar height

Suppose a measurable support $S$ on the circle admits a real height whose endpoint sum minus interior sum is at least $c\|Ld\|^2$ on every four-term progression in $S$, with $c>0$ and integer $L$ coprime to three. Then $S$ has measure at most $5/9$. The two intervals above attain the bound for $L=2$.

On any translate of the nine-point grid, every nonzero grid step would give a strictly positive defect. Any six occupied sites either contain an entire residue class modulo three, or their complement has one point in each residue class. In the first case sum the defects of the three walks of step three starting on the occupied class. Each height has total coefficient zero. In the second case normalize two missing points to $0,1$ by a translation and multiplication by a unit modulo nine. The third is $2,5$ or $8$. Each resulting triple is a three-term progression of unit step, so the six occupied sites are an affine image of $0,1,2,3,4,5$. On those six sites the progressions $(0,1,2,3)$, $(1,5,0,4)$ and $(2,3,4,5)$ again have defects summing to zero. Both possibilities contradict strict positivity. Averaging the occupancy of translated grids now gives $9|S|\le5$, with $|S|$ denoting Haar measure. MattGaiser's board notes #73306 and #78805 treat related restrictions on carries. The scalar-height argument here assumes only the displayed defect inequality. [Lean nine-point obstruction](four_term/NineGrid.lean) · [Problem board](https://lefttosolve.com/p/Erdos142.erdos_142)

In two dimensions the product has area $25/81$. A single convex region can attain at most $1/4$. Any support containing the entire product can have area at most $83/243$, and six exact grid certificates localize the possible additions. [Planar support restrictions](four_term/PlanarSupports.md)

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

The same lower bound is realized deterministically in $O(K_N(\log N)^C)$ bit operations for an absolute constant $C$, where $K_N=N(\log N)^{1/4}\exp(-2\sqrt{2\log(9/5)\log N})$. The algorithm outputs $\Theta(K_N)$ distinct integers in $[1,N]$. The following finite construction keeps all height and progression checks in integer arithmetic. In the same dimension $m$, put $Q=\lceil N^{1/m}\rceil$. Choose distinct odd primes $q_i$ between $16Q$ and $32Q$. The prime number theorem gives more than $m$ such primes for all sufficiently large $N$. Their product $P$ is at least $16^mN$ and at most $N\exp(O(m))$.

Choose units $\gamma_i\bmod q_i$ so that every $1\le d<N$ has
$$
\sum_i t_i(d)^2>m,\qquad t_i(d)=\text{centered representative of }2\gamma_i d\pmod {q_i}. \tag{2}
$$
To prove the choice exists, independently randomize the units. Fix a nonzero integer vector $t$ of squared norm at most $m$. For primes at its zero entries, their product $P_0$ must divide $d$, leaving at most $(N-1)/P_0$ choices. For each nonzero entry the chance of a match is at most $1/(q_i-1)$, since $q_i>2\sqrt m$. The expected count of matching differences is at most $N/\prod_i(q_i-1)$. The zero vector cannot match since $P>N$. There are at most $8^m$ candidate vectors, because $\sum|t_i|\le m$, and signs and stars-and-bars give at most $2^m\binom{2m}{m}$ choices. The expected total count is less than one.

The method of conditional expectations chooses the units deterministically. For each candidate short vector, the already chosen units prescribe one congruence for $d$ at every fixed coordinate. Add zero congruences at unchosen zero coordinates. At each unchosen nonzero coordinate require $q_i\nmid d$ and multiply by $1/(q_i-1)$. Inclusion–exclusion counts the admissible $d\in[1,N-1]$: each term is a single Chinese remainder class counted by floor division. Try all units for the next coordinate and take the one minimizing the conditional expectation. The final count is an integer strictly below one. Common denominators have $O(\log N)$ bits. With $m$ chosen above, enumerating short vectors, inclusion–exclusion subsets and candidate units takes $\exp(O(m))\operatorname{polylog}(N)$ bit operations.

For a residue $z$ with $z/q_i\in T$, its integer height is $4q_i^2F(z/q_i)$. This is $4z^2$ on the low arc and $(2z-q_i)^2-8q_i^2$ on the high arc. Run the single index $n$ through a full period $P$ with $z_i=\gamma_i n\bmod q_i$. By the Chinese remainder theorem these are independent uniform residues. Their joint chance of hitting all arcs is at least $(5/9-O(1/Q))^m\gg(5/9)^m$. Conditional on this event they remain independent, and the total integer height has variance $O(mQ^4)$. A Chebyshev window of length $O(Q^2\sqrt m)$ captures at least half the conditional mass. Some bin of width $m$ in the fixed integer binning therefore has unconditional density $\gg(5/9)^m\sqrt m/Q^2$.

Four indices at common difference $1\le d<N$ in the same bin contradict (2). Indeed their integer height defect is at least $4\sum_i t_i(d)^2$ and at most $2m$. At least one interval of length at most $N$ contains a share of such a bin large enough for the asserted bound. The following extraction finds the points without scanning the ambient interval. [Lean integer heights and shell summation](four_term/FourShell.lean)

## Listing the points in output-sensitive time

Split the primes into groups of sizes $\lfloor m/2\rfloor$ and $\lceil m/2\rceil$, with products $P_A,P_B$. Each is at most $\sqrt N\exp(O(m))$, since $Q=\exp(O(m))$ at the chosen dimension. Scan each partial period separately. For each surviving index record its integer height and its CRT contribution. On side $A$ the contribution at index $i$ is $P_B(iP_B^{-1}\bmod P_A)$, and on side $B$ use the analogous expression with the groups interchanged. Each full-period admissible tuple occurs once as $(x+y)\bmod P$ for one recorded contribution from each side. If a group is empty its sole record has height and contribution zero.

There are only $O(mQ^2)$ possible integer heights per side. Compute the exact mean and variance of the admissible total height from the two partial histograms. Round a two-standard-deviation window out to bin boundaries. Bisect this range of bin indices, each time keeping the side with the greater average count per bin. Every range count is computed from the left histogram and prefix counts in the sorted right histogram at the two translated height cutoffs. The final bin retains at least the initial average, which suffices by the Chebyshev bound. This takes a polynomial in $\log N$ times the partial histogram size. Sort the contributions on side $B$ separately at each height. For a fixed record on side $A$, exactly $m$ integer heights on side $B$ could place the sum in the chosen bin. For any candidate interval $[z,z+\ell)$, $\ell\le N$, the right contributions that land there with this left record occupy at most two intervals modulo $P$. Binary searches in the sorted lists count these contributions without enumerating their elements.

Partition $[0,P)$ into $\lceil P/N\rceil$ successive intervals of length at most $N$. Stop at one whose count is at least the average over these intervals. Since $P\ge N$, its count is at least $N/(2P)$ times the full bin population. The search costs $\sqrt N\exp(O(m))$ times a polynomial in $\log N$, including all candidate intervals because $P/N=\exp(O(m))$. Once an interval is chosen the same sorted-list slices enumerate its elements. Subtract its start and add one to obtain points in $[1,N]$.

For a precise output cap let $M_T$ be the product of the numbers of allowed residues at the primes. Stop reporting after $\lceil (N/P)M_T\lfloor\sqrt m\rfloor/(\max_i q_i)^2\rceil$ points, or when the chosen interval is exhausted. Both this cap and the proved lower bound on the interval population have order $K_N$, using $M_T/P=(5/9)^m\exp(O(m/Q))$ and $\max_i q_i\asymp Q$. Locating and reporting the selected elements therefore costs $O((K_N+\sqrt N\exp(O(m)))(\log N)^C)$, including sorting the output. At the chosen dimension $K_N$ dominates the preprocessing term. This proves the advertised bound, which is $o(N)$ asymptotically.

The accompanying program implements this deterministic construction. It saves work on small instances by choosing primes just large enough that $\prod(q_i-1)>N$ times the actual number of nonzero short vectors. For the chosen asymptotic dimension the primes still have size $O(Q)$ by the same prime-counting estimate, and $P>N$. For example, run the following command from the workspace root. [Python construction](four_term/construct.py)

```sh
.venv/bin/python research/erdos142/four_term/construct.py 1024 3
```

The default lists the full selected bin within the chosen window. Pass `--bound-size` to apply the asymptotic output cap. The theorem is about large $N$; the finite examples exercise the algorithm and do not optimize small-set sizes.

At $N=10^9$ and $m=4$ the uncapped program returns 655 points using moduli $547,557,563,569$ and slopes $20,69,30,1$. Exhaustively checking each ordered pair of possible first and second terms verifies that no four-term progression occurs.

Lean 4.33.1 checks the one-dimensional geometry, integer height formulas, nine-point obstruction and finite shell implication. Given positive moduli and the short-step inequality (2), `integer_window_card_le_r` bounds the size of the integer window defined by those same residue and height tests by the pinned formal-conjectures value `Erdos142.r 4 N`. The theorem accepts arbitrary digit offsets, including those induced by translating the selected interval. The existence, counting, runtime and optimization arguments for this deterministic algorithm are written proofs. [Residue-to-integer identities](four_term/FourDigit.lean) · [Finite progression-free certificate](four_term/FourCertificate.lean) · [Integer window theorem](four_term/FourResidueCertificate.lean)
