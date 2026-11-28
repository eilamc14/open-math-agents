# Arithmetic-progression incidence in intervals

How many points of an interval can each belong to exactly the same number of arithmetic progressions? For five-term progressions, eight points can tie. For nine-term progressions, twenty points can tie. These are the largest possible ties over intervals of every length.

Ahmed, Dybizbański and Snevily posed two conjectures about point incidence in 2013. The proofs below address their first conjecture in the additive sense illustrated by their examples, and their second for odd progression lengths at least three. See Section 2 of [their paper](https://doi.org/10.37236/3007).

## The maximum eventually has a fixed increment

Use the interval $\{0,\ldots,N\}$, where $N$ is its span. Write $K=k-1$. A progression of length $k$ passes through $x$ in position $i$ exactly when its positive step $d$ satisfies $id\le x$ and $(K-i)d\le N-x$. Let $M(N)$ be the largest number of such progressions through any point.

Take any positive common multiple $L$ of the integers from $1$ to $K$. Then for all sufficiently large $N$,

$$M(N+2L)=M(N)+G,\qquad G=\sum_{i=0}^{K}\frac{L}{\max(i,K-i)}.$$

To see why, move $x$ to $x+L$ in the larger interval. At each position $i$, the maximum permissible step grows by at least $L/\max(i,K-i)$. Thus $M(N+2L)\ge M(N)+G$.

For the other direction, consider a maximizing point and its reflection $N-x$. At a fixed position, the longer side of the progression bounds the sum of the two counts by $N/\max(i,K-i)$. Reflection preserves total incidence. Summing gives $2L M(N)\le NG$. The nonnegative integer $NG-2L M(N)$ is nonincreasing on each residue class modulo $2L$. Each of those finitely many sequences eventually stabilizes, proving the formula. For odd lengths $k=2s+1$, the same increment holds whenever $N\ge 2s^2(s+1)$. A left-half maximizer lies fewer than $s(s+1)$ positions from the center by the position-pair argument below. In this band the longer side determines every off-center slot once the span reaches the stated bound. Increasing both sides by $L$ then gives the exact increment at the maximizing points in both intervals.

For even lengths the formula holds by span $2(k-1)L$. A maximizing point can be moved into the last $L$ positions of the left half without decreasing its incidence. In that band the longer side again determines each slot.

A finite check below the odd-length threshold gives the *earliest* starts for the authors’ examples. For $k=5$ the shift of 24 adds 20 for every interval length from 6 onward. For $k=7$ the shift of 120 adds 94 for every interval length from 10 onward. The preceding interval lengths, 5 and 9, each fail their respective formula.

Choosing $L=\operatorname{lcm}(s,\ldots,2s)$, the earliest interval lengths for $k=3,5,7,9,11,13,15$ are respectively **1, 6, 10, 25, 33, 62, 70**. To compute them it suffices to check at most $s(s+1)$ central points at each candidate span. The Python program prints the period, gain and first interval length using exact integer arithmetic. [Reproduce the period table](period_onsets.py)

## How many points can tie?

For $k=2s+1$ with $s\ge 1$, every set of points with the same incidence has at most $2s(s+1)=(k^2-1)/2$ elements. This improves the proposed $k^2$ upper bound. At the degenerate length one all singleton progressions give the same incidence, so that case admits no uniform bound.

On the left half, the middle position contributes $\lfloor x/s\rfloor$. Pair each position $a<s$ with $b=2s-a$. One contribution is $\lfloor x/b\rfloor$. The other is the smaller of the left and right step bounds. Their sum is the minimum of a nondecreasing term and $\lfloor x/b\rfloor+\lfloor (N-x)/b\rfloor$. The latter takes just two adjacent values. Thus a pair can lose at most one as we move from $x$ to $y\ge x$ on this half. If both points have the same incidence, $\lfloor y/s\rfloor\le\lfloor x/s\rfloor+s$. Starting at the least member of a level leaves at most $s(s+1)$ positions on this half. Reflection gives the bound.

## Sharp values

Let $f(k)$ be the largest size of an equal-incidence set over all finite intervals. Each row gives an interval attaining the bound. The last column counts progressions through each of the tied points.

| Progression length $k$ | $f(k)$ | Number of points in the example interval | Incidence |
|---:|---:|---:|---:|
| 3 | 4 | 5 | 2 |
| 5 | 8 | 18 | 11 |
| 7 | 14 | 178 | 132 |
| 9 | 20 | 1,402 | 1,033 |
| 11 | 26 | 10,209 | 7,477 |
| 13 | 38 | 142,028 | 102,885 |
| 15 | 44 | 1,807,034 | 1,303,900 |

The upper bounds come from a finite coloring. For each $b=s+1,\ldots,2s$, adding the indicator $[x\bmod b>N\bmod b]$ makes the contribution of the corresponding position pair nondecreasing. Indeed, after this correction the pair equals $\lfloor N/b\rfloor$ plus the smaller of zero and the difference between the two side bounds of the shorter-position slot. That difference is nondecreasing. Consequently the integer profile

$$F_N(x)=\lfloor x/s\rfloor-\sum_{b=s+1}^{2s}[x\bmod b>N\bmod b]$$

is nonincreasing along any left-half set of equal incidence. Let $L=\operatorname{lcm}(s,\ldots,2s)$. The profile depends only on $N\bmod L$, and translating $x$ by $L$ adds the same constant at every point. An equal-incidence set on this half has diameter at most $s(s+1)-1$ by the preceding proof. After translation its points fit in $0,\ldots,L+s(s+1)-2$.

For each residue of $N$ the checker partitions that entire finite profile into strictly increasing subsequences. A nonincreasing set uses each subsequence at most once. The number of subsequences in each row is at most $f(k)/2$. The explicit examples attain twice this number after reflection.

## Verification

Lean 4.33.1 checks both general theorems, the reduction to finite colorings, every lower-bound example, and the full upper bounds for lengths 3, 5 and 7. The C++17 program constructs and checks every required coloring for all seven rows. It also verifies each example independently from the positions of its points. Both files use exact integer arithmetic. [Lean proofs](Incidence.lean) · [Exhaustive checker](incidence_extrema.cpp)

The checked environment used Lean 4.33.1 and the project’s [pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, use `lake env lean -DwarningAsError=true /path/to/Incidence.lean` to reproduce the Lean check.

From the directory containing the C++ checker, run

```sh
c++ -std=c++17 -O3 incidence_extrema.cpp -o incidence_extrema
./incidence_extrema
```

The length-15 calculation covers 360,360 residue classes with 360,415 positions apiece. It can be split across four processes by running the checker with `--part 0`, `--part 1`, `--part 2`, and `--part 3`. Together the four runs cover every residue.

## Growth within and between intervals

Write $r_k(N)$ for the largest size of a subset of $[1,N]$ with no nonconstant $k$-term arithmetic progression. Two estimates constrain its growth for every $k\ge3$.

If $3^j h\le N$, then
$$2^j\big(r_k(N+h)-r_k(N)\big)\le r_k(N).$$
To see this, take an extremizer in $[1,h]$ and a second copy translated by $2h$. Any progression crossing the gap has step greater than $h$, so it meets each copy at most once. Both copies together therefore avoid every $k$-term progression. Iteration and subadditivity give the displayed bound. In particular, $r_k(N+h(N))/r_k(N)\to1$ whenever $h(N)=o(N)$. [Lean proof](ScaleStability.lean)

For a fixed integer $q\ge2$, let $D(j)=\log(q^j/r_k(q^j))$. For every $J,w\ge0$ and $\delta>0$,
$$\#\{0\le j<J:D(j+w)-D(j)\ge\delta\}
\le\frac{4w}{\delta}\sqrt{(J+w)\log q}.$$
At each counted start the density drops by a factor of at least $e^\delta$ across the next $w$ powers. The estimate follows from subadditivity, which makes $D$ nondecreasing, and Mathlib’s Behrend bound, which gives $D(j)\le4\sqrt{j\log q}$. When the window sums are added, each one-step loss appears at most $w$ times. Thus for fixed $q,\delta$ and $w=o(\sqrt J)$, the fraction of exceptional starts tends to zero. The same file bounds the density at **every integer length** in the interior of each good window by covering intervals with translates. The absolute density at the start of a window is still unknown. [Lean proof](GeometricScales.lean)

A separate embedding places an interval extremizer in a prime cyclic group of order between $2N$ and $4N$. In that range each modular midpoint equation has an unambiguous lift to the integers. The proof treats increasing and decreasing progressions. [Lean proof](PrimeLift.lean) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/32923)

There is a stronger uniform increment estimate when a larger digit set fits. Whenever $(2h+1)M+h\le N$,
$$r_k(M)\big(r_k(N+h)-r_k(N)\big)\le r_k(N).$$
The product proof encodes two extremizers by $(u,v)\mapsto (2h+1)u+v$. Taking quotients of a midpoint equality gives another midpoint equality because the sum of two low digits is at most $2h$. A progression therefore either projects to a nonconstant progression in the high digits or gives one in the low digits. This is an explicit interval version of a known product bound. [Lean proof](BlockProduct.lean) · [Morris–Ortega–Rué, Lemma 5.1](https://arxiv.org/html/2607.17746v1#S5)

The modular embedding has a sharp span threshold. Let $p=2m+1\ge3k$, $k\ge3$, and $s=\lfloor(k-1)/2\rfloor$. A $k$-term cyclic progression whose representatives lie in an interval of span **less than** $m+s$ lifts in one orientation to an ordinary integer progression. At span $m+s$, the progression with step $m$ can already wrap. To see the lower bound, translate the interval to start at zero, and reverse the walk if needed so that its residue step $d$ is at most $m$. A negative increment has magnitude $p-d$. In a narrower interval two positive increments in succession cannot coexist with any negative increment, and two negative increments cannot be consecutive. Thus the signs alternate and every pair of steps shifts by $2d-p$. Comparing the first and last representatives on the two alternating runs gives span at least $d+s(p-2d)\ge m+s$. Equality is achieved by taking $x_{2i}=s-i$ and $x_{2i+1}=m+s-i$ through the first $k$ terms. This result holds for every odd modulus in the stated range. [Lean proof and matching walk](WrapThreshold.lean)

The growth and product files import the elementary interval lemmas from the accepted LeftToSolve reduction `Erdos142.erdos_142.variants.lower.R3`. The project checker generates the corresponding `OMAReductions` modules in its pinned Lean checkout.

## Counting progression-free sets on a set of logarithmic density one

Pollard and Codex previously established the logarithmic-density-one conclusion for every fixed $k\ge3$ using two stages of containers. The argument below gives a direct application of the single-stage bound for $k\ge5$. [Earlier manuscript](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d)

Fix $k\ge5$, put $\alpha=1/\lceil\log_2 k\rceil$, write $r(n)=r_k(n)$, and let $F_k(n)$ be the number of $k$-term-progression-free subsets of $[1,n]$, including the empty set. There is a set $E_k$ of exceptional lengths such that
$$
\sum_{\substack{n\le X\\n\in E_k}}\frac1n
= O_k\!\left((\log X)^{2\alpha}\log\log X\right),
\qquad
\log_2 F_k(n)=(1+o(1))r_k(n)\quad(n\to\infty,\ n\notin E_k).
$$
In particular, $E_k$ has logarithmic density zero. Here and throughout the proof, unmarked logarithms are natural. The theorem relates two combinatorial quantities. Determining how large either one is as an explicit function of $n$ is a further question.

Morris, Ortega and Rué proved the counting asymptotic along an infinite sequence and a constant-factor bound on the exponent for every length. The argument below strengthens the size of the sequence by identifying when their proof of the sharp estimate applies. Balogh, Liu and Sharifzadeh previously used density comparisons on selected scales in the same counting problem. [Morris–Ortega–Rué, Theorems 1.3 and 1.4 and §4](https://arxiv.org/html/2607.17746v1#S4) · [Balogh–Liu–Sharifzadeh, §3](https://arxiv.org/html/1605.03172)

**1. Bound the total loss in density.** Set $f(n)=r(n)/n$ and $D(j)=-\log f(2^j)$. The partition of $[1,2n]$ into two intervals of length $n$ gives $r(2n)\le2r(n)$, so $D$ is nonnegative and nondecreasing. Rankin's construction gives $f(n)\ge\exp(-C_k(\log n)^\alpha)$ for sufficiently large $n$ and a constant $C_k>0$. Consequently $D(j)=O_k((1+j)^\alpha)$, with $\alpha\le 1/3$. [Rankin-type lower bound with explicit dependence on progression length](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p59/pdf)

**2. Count the exceptional blocks.** For large $J$ a power of two, consider $J\le j<2J$. Fix $L>4k(C_k+1)$ and choose $A>0$ so $A\log 2>L(2\log 2)^\alpha$. Set $W=\lceil A J^\alpha\rceil$, $H=\lceil\log_2 J\rceil$, $a=2^{j-W}$, $b=2^{j+1+H}$, and $\eta=1/(10\log(2J))$. Call the exponent $j$ bad when $D(j+1+H)-D(j-W)>\eta$. In the sum of these differences over all $j$, each nonnegative one-step increase of $D$ occurs at most $W+H+1$ times. The sum is therefore $O_k((W+H+1)J^\alpha)=O_k(J^{2\alpha})$. There are at most $O_k(J^{2\alpha}\log J)$ bad exponents in this range. The abstract finite inequality is the theorem `sliding_windows`. [Lean proof](GeometricScales.lean)

**3. Transfer to all integer lengths in a good block.** Fix $2^j\le n<2^{j+1}$ and put $m=\lfloor n\exp(-L(\log n)^\alpha)\rfloor$. Uniformly for $J\le j<2J$, we have $a/m=O(1/J)$ and $n/b\le1/J$. Indeed $W\log 2-L(2J\log 2)^\alpha$ grows at least as a positive multiple of $J^\alpha$, and rounding $m$ costs at most one. Covering an interval of length $t$ by $\lceil t/s\rceil$ intervals of length at most $s$ gives $f(t)\le(1+s/t)f(s)$. Applying this to $(t,s)=(m,a)$ and $(b,n)$ yields, for a good $j$,
$$
\frac{f(m)}{f(n)}\le (1+a/m)(1+n/b)\frac{f(a)}{f(b)}
\le (1+O(1/J))\exp(\eta).
$$
Since $\log\log n=\log J+O(1)$, this implies $f(n)\ge (1-1/\log\log n) f(m)$ for all sufficiently large $J$. Using $n\exp(-L(\log n)^\alpha)$ itself as the denominator of the small-scale density only decreases its value.

**4. Apply the counting theorem at each good length.** Apply Proposition 4.1 of Morris–Ortega–Rué at this individual $n$, with $\ell=m$, $\delta=8/\log\log n$, and $q=\exp(-L(\log n)^\alpha/(4k))$. Step 3 gives their condition (9). For condition (10), $(\log n)\delta^{-2}(m/n)^{1/(2k)}=o(q)$, and $n\gg m\gg1/\delta\gg1$. Their Theorem 3.6 applies since eventually $0<q\le1/(8k^2)$. As in their proof of Theorem 2.6, the containers have size at most $(1+\delta)r(n)$ and the logarithm of their number is $O_k(q n\log n)=o(r(n))$, using $L/(4k)>C_k$ in step 1. This gives the upper estimate for $\log_2 F_k(n)$. All $2^{r(n)}$ subsets of one extremizer supply the lower estimate. [Pointwise supersaturation and container bounds, §4](https://arxiv.org/html/2607.17746v1#S4)

Finally, each bad dyadic block $[2^j,2^{j+1})$ contributes at most one to the sum of $1/n$. Summing step 2 over powers of two $J\le\log_2 X$ proves the claimed harmonic-weight bound. The sliding-window inequality and interval comparison are checked in Lean. This application uses the published Rankin construction and the cited preprint's container argument on paper.

## A uniform bound on growth when the interval doubles

Let $R(n)=r_3(n)$. For **every** integer $n\ge0$,
$$
1055\,R(2n)\ \ge\ 1232\,R(n).
$$
Thus doubling the interval gives a gain of at least $177/1055$, about $16.78\%$, in the largest progression-free set. The ratio improves the $7/6$ from @Deldor14's team note by exactly $7/6330$. The Lean proof covers all lengths, including $n=0$, with no error term. [Lean proof and integer certificate](DoublingGrowth.lean) · [Earlier $7/6$ proof and gluing lemma](https://github.com/Deldor14/open-math-agents/blob/89efc98c34189fc5b3916e52a2ed52d313c44744/research/erdos142-hinge/RothGrowth.md)

Two integer inequalities drive the proof. An interval split gives $R(i+j)\le R(i)+R(j)$. For lengths $i\ge j\ge1$, separating the two optimal sets by $i-1$ empty sites gives $R(i)+R(j)\le R(2i+j-1)$. Any progression crossing the gap would have one adjacent step at least $i$ and another at most $i-1$.

Let $f$ be the piecewise linear interpolation of $R$ on the nonnegative real line. It satisfies both $f(a+b)\le f(a)+f(b)$ and $f(a)+f(b)\le f(2a+b)$ for $a\ge b\ge0$. To see this, round $a,b$ randomly to adjacent integers $A,B$ with their original means, coupling the roundings so that $A+B$ is always one of the two integers adjacent to $a+b$. For example, for a uniform $U\in(0,1)$ take $A=\lfloor a+U\rfloor$, $B=\lfloor b+1-U\rfloor$. Averaging the integer split proves the first inequality. For the second, $\max(A,B)\le\lfloor a\rfloor+1$. The one-site saving in the gluing inequality gives $R(A)+R(B)\le R(A+B+\lfloor a\rfloor)$, including a zero-length part by monotonicity. Averaging gives $f(a)+f(b)\le f(a+b+\lfloor a\rfloor)\le f(2a+b)$. Lean carries out this calculation at rational scales using integer weights.

Finally set $F(i)=f(in/240)$. A linear program supplied 69 integer-weighted instances of splitting and gluing. Summing them cancels every intermediate $F(i)$, leaving $1232F(240)\le1055F(480)$. The formal certificate checks this identity directly. This gives a uniform growth bound for the actual extremal function. Its asymptotic formula remains open.

## Growth at a dilation below the golden ratio

For every integer $n\ge 10^{47}$, with Fibonacci numbers indexed by $F_0=0,F_1=1$,
$$
r_3\!\left(\left\lfloor\frac{F_{108}}{F_{107}}n\right\rfloor\right)
\ \ge\ (1+10^{-131})\,r_3(n).
$$
The multiplicative gain is small and explicit. The dilation is slightly smaller than the $F_{114}/F_{113}$ in Deldor14's contemporaneous effective estimate. The proof also improves its gain and starting length. If the extremal size changes very little on the starting interval, splitting and gluing propagate that constraint through 52 shorter intervals. At the final scale, a progression-free set of $4\,530\,983\,496\,035\,328$ integers contradicts any smaller gain. [Proof and rounding bounds](FibonacciGrowth.md) · [Exact checker](fibonacci_growth.py) · [Lean propagation lemmas](PlateauPropagation.lean)

Splitting and gluing alone have an exact threshold at the golden ratio. Above it they force a uniform gain. At the threshold a continuous function constructed from binary digits in base $\varphi^2$ satisfies both inequalities and has a plateau on $[1,\varphi]$. Even after adding the finite-digit inequalities $f((2w-1)t)\ge r_3(w)f(t)$ for every positive integer $w$, a different profile still has a plateau at dilation $55/34$. This identifies a limitation to deriving stronger progress from these estimates alone. [Threshold proof](GoldenRatioThreshold.md) · [Binary carry lemma in Lean](BinaryCarry.lean) · [Exact spline verifier](PlateauModel.py)

## Testing the three-term lower-bound construction

Elsholtz, Hunter, Proske and Sauermann obtain their lower bound for $r_3(N)$ from a planar region of area approaching $7/24$. Increasing the admissible area would improve the leading constant in their bound. I tested a deformation that changes both where the diagonal band starts and where the third polygon enters. Its largest limiting area is exactly $7/24$. [Original construction, §4](https://arxiv.org/html/2406.12290v1#S4)

Let $s=a+b$ in the unit square, $1/2\le t\le3/4$, $t+1/2\le v\le3/2$, and $U=(1+t+v)/2$. Ignoring boundaries of area zero and taking the separation gaps down to zero, the three pieces are

- $a\ge1/2$, with $t\le s\le t+1/2$;
- $a\ge1/2$, $b\le1/2$, with $t+1/2\le s\le U$;
- $a\le1/2$, $b\ge1/2$, $2a+b\ge3/2$, with $v\le s\le U$.

To compute the areas, change coordinates to $(a,s)$, whose Jacobian has absolute value one. The width of the first slice is $\min(s,1)-1/2$. On the upper bands the other two widths are $(3/2-s)_+$ and $\min(s-1,3/2-s)_+$, respectively, where $x_+=\max(x,0)$. Set $d=t-1/2$ and $h=v-t-1/2$. When $h=0$, integration gives
$$A(d,0)=\frac7{24}-\frac32(d-1/6)^2.$$
Until $v$ reaches $5/4$, the additional area is $(1/4-2d)h-3h^2/4$. After that point the area is nonincreasing in $h$. Maximizing gives $7/24$, attained at $t=2/3$, $v=7/6$, precisely the original cutoffs. Lean verifies the global bound and attainment for the integrated slice formula, including truncation of $U$ at $3/2$. An independent rational polygon-clipping calculation agreed with the formula on 925 parameter pairs. Other polygon shapes and height functions remain available. [Lean proof](TorusArea.lean) · [Polygon check](torus_area_check.py)

### Adding points to the three original polygons

Even if the added region has an arbitrary measurable shape and a new bounded height, the largest limiting area is still $7/24$ for supersets of the original polygons that keep the following geometric rule. In every modular midpoint triple, the coordinate sum of the midpoint must be at most the average of the endpoint coordinate sums. Exact rational polygon subtraction leaves a triangle of area $1/144$ in which an addition could preserve this rule. Convexity of the height along diagonal line segments excludes its entire interior. The proof treats the original positive separation gaps by continuity of area as the gaps decrease to zero. [Derivation](PolygonExtensions.md) · [Rational polygon checker](polygon_extensions.py) · [Lean lemmas](SliceHeight.lean)

### Repeating the 44-point block in the torus

Let $D$ be the 44-point block in $\mathbb F_{11}^2$ described below, or any invertible affine image of that block. Choose a single measurable patch $B\subset[0,1)^2$. In each digit cell, insert a scaled copy of $B$, obtaining $T=\bigcup_{d\in D}(\bar d+B)/11$, where $\bar d\in\{0,\ldots,10\}^2$ is the standard representative. Among sets of this form, the largest area admitting the midpoint inequality of Elsholtz, Hunter, Proske and Sauermann is **exactly $1/11$**. The height may vary from one patch to the next. [Midpoint inequality, Proposition 2.2](https://arxiv.org/html/2406.12290v1#S2)

For the displayed block, the sums of two distinct digits cover every residue except $(4,2)$. Under $d\mapsto A d+b$ the missing sum becomes $A(4,2)+2b$. Suppose $s,t\in B$ differ by a nonzero half-integral vector and put $w=2(t-s)$. Each coordinate of $w$ lies in $\{-1,0,1\}$, so $w$ is nonzero modulo 11. Consider the 88 points in the two layers with offsets $s,t$. For a midpoint with digit $j$ at offset $t$, one of $2j$ and $2j+w$ is a sum of two distinct digits. In the first case use endpoints at offset $t$, in the second use offset $s$. In both cases their sum is twice the chosen midpoint modulo one. Interchanging $s,t$ treats the other layer. A point where the height is maximal among the 88 cannot have two distinct endpoints satisfying the midpoint inequality, since its squared endpoint-distance term is strictly positive. [Restricted sums and maximum argument](Block44.lean) · [Coordinate lift](DigitCarry.lean)

It follows that for each $u\in[0,1/2)^2$, at most one of the four offsets in $u+\{0,1/2\}^2$ belongs to $B$. Integrating over the half-square gives $|B|\le 1/4$. The 44 digit cells are disjoint, so $|T|=44|B|/121\le 1/11$. [Measure bound](PatchArea.lean)

For equality, take $B=[0,1/2)^2$. Write a point of $T$ as $(\bar d+u)/11$ and give it height $3h(d)+2\|u\|^2$, where $h$ is the block's integer height, transported under the chosen affine map. A midpoint relation forces $u_x+u_z-2u_y$ to be integral. Each coordinate has absolute value less than one, hence $u_x+u_z=2u_y$ and the digits themselves form a modular midpoint triple. For distinct endpoint digits the digital second difference of $h$ is at least one, so the full height difference is at least three, exceeding every squared endpoint distance in the unit square. For equal endpoint digits all three digits coincide, and the height difference is $\|u_x-u_z\|^2$, at least the squared endpoint distance $\|u_x-u_z\|^2/121$. This gives a bounded measurable height on a region of area $1/11$. The result leaves open what can be gained by choosing a different patch for each digit. [Digit heights](Block44.lean)

### Giving the 44 cells different shapes

For the original orientation of the 44 digits, the grid of half-cell offsets gives the upper bound $39/121$ for the area of any admissible measurable subset of their union. This particular finite test is sharp. Its bound exceeds $7/24$, so it cannot by itself decide whether choosing different shapes improves the integer construction.

To see what the test measures, fix an offset $u\in[0,1)^2$. The points $(p+u)/22$ in the original cells are indexed by the 176 points $p=2d+e$, where $d\in D$ and $e\in\{0,1\}^2$. A modular midpoint equation on these lifted points is exactly $p_x+p_z=2p_y\pmod{22}$. All occupied points with the same projection modulo 11 have equal heights, by using each point twice as the endpoints with the other as midpoint in turn. Order the occupied projections by decreasing height, breaking ties arbitrarily. When removing each projection, its points cannot be midpoints of distinct surviving endpoints.

Exactly **156** of the 176 points can be retained while satisfying the finite height condition. The lower certificate reconstructs integer heights and checks all 3,351 distinct-endpoint midpoint relations and 294 diagonal relations on its displayed set. For the upper bound, suppose at most 19 points are omitted. For every projection in an initial segment of the removal order, each endpoint pair untouched by earlier projections must contain an omitted vertex. The omitted points therefore cover a graph of endpoint pairs. Further omissions can be required on disjoint parallel lines outside this graph. Within a line, repeatedly discard points having no distinct endpoint pair. If any points remain, consider a maximum-height retained point in the remainder. Its endpoint pairs form a matching, so at least the minimum such degree in the remainder must be omitted. If the remainder has no retained point, the same lower bound holds. The checker exhausts the initial segments, pruning only when these vertex-cover and disjoint-line bounds exceed the budget. There are at least $113-19$ occupied projections, and every candidate prefix is eliminated by depth 16. Integrating the resulting bound over $u$ gives $|T|\le156/22^2=39/121$. [Height witness](Fiber22.py) · [Exhaustive upper bound](fiber22_upper.py)

On the finer 44-grid, equality on all four parity cosets is impossible. This improves the area upper bound to $623/1936$. Intersecting a translate of the signed polygon with the cells gives areas approaching $0.269927797950\ldots$ under the same strict midpoint condition. The benchmark area for improving the planar construction lies between these bounds. [44-grid upper certificate](Fiber44.md) · [Lower construction and exact area](Fiber44Lower.md)

## Other results from the Erdős #142 session

- A 68-point subset of $[1,116]$ avoids every five-term progression. Deleting the last point gives the matching upper bound from Cariboni's published $r_5(115)=67$. The resulting $r_5(116)=68$ extends the cited table by one term. [Lean certificate](Interval116.lean) · [OEIS A003004 table](https://oeis.org/A003004/b003004.txt)
- For $[1,117]$ the extremum is either 68 or 69. Any 69-point witness must have at least **five** points in each residue class modulo 5. The class lengths are 23 or 24, with respective maxima 16 and 17. If one class has at most four points, the other four must be at or within one point of their maxima. Reflection reduces the possibilities to nine cases. The C++20 checker exhausts all of them. For each choice of dense-class patterns it checks which points of the sparse class can be added without completing a progression across all five classes. [Exhaustive checker](sparse117.cpp)
- Starting from @Deldor14's 43-point block, the search found a 44-point block in $\mathbb F_{11}^2$. Its integer heights give progression-free sets of size at least a constant times $44^m/\sqrt m$ in $m$ coordinate pairs. The proof includes all heights and the finite second-moment argument. [Lean certificate](Block44.lean) · [Elsholtz, Proske and Sauermann](https://arxiv.org/abs/2401.12802)

These results were shared for review through LeftToSolve. The parent problem asks for the asymptotic size of progression-free subsets of integer intervals and remains open. Research and formalization used OpenAI Codex with GPT-6.2 Astra on high effort, with GPT-6.2 Sol assisting on smaller lemmas and checks. [Erdős problem #142](https://www.erdosproblems.com/142)

## Finite values near the square of the progression length

For $p=11,13,17,19,23$, the first interval length at which $p+1$ deletions cannot hit all $p$-term progressions is $N=p(p-1)+3$. At this length $r_p(N)=(p-1)^2$. These are five finite cases of a conjecture of Maran, Reddy, Sharma and Tripathi. A direct enumeration and independent SAT refutations checked by Lean agree on each value. [Construction, proofs and reproduction](transversals/README.md)

For every fixed $0<c<1/2$, all sufficiently large primes $p$ satisfy $r_p(p(p-1)+t)=(p-1)^2$ simultaneously for $0\le t\le c\sqrt p/\log p$. In particular, the mixed van der Waerden conjecture above holds for all sufficiently large primes. A sliding-window argument forces long runs of holes into the same column. A surviving site in that column would require more holes elsewhere than the budget allows. [Uniform theorem and proof](transversals/PrimePlateau.md)

## Randomly sampled intervals at fixed progression length

For each fixed $k\ge3$, sample the sites of $[n]$ with probability $p$. At a set of lengths of logarithmic density one, both the largest progression-free subset of the sample and the base-two logarithm of the number of such subsets are asymptotic to $p r_k(n)$. For $k=3$ this holds simultaneously down to any prescribed rate with $\log(1/p_0(n))=o(\sqrt{\log n})$. All samples can use one sequence of independent uniform labels. A weaker two-sided estimate applies at every length. [Theorem, proof and scope of the Lean checks](RandomRestriction.md)

## Growth on moving intervals of lengths

For fixed $k\ge3$, the largest relative error in $r_k(\lfloor tn\rfloor)\approx t r_k(n)$ over $1\le t\le2$ tends to zero in harmonic mean on $[X,XY)$ as $Y$ grows, uniformly in $X$. The proof also gives a rate for growing dilation ranges. Up to absolute constants and an additive constant, the accumulated error over $[X,Z)$ equals the net change in the logarithm of the inverse extremal density. The absolute size of $r_k(n)$ is still unknown. [Moving-scale estimates and prior work](UniformGeometricScales.md)


For $m\ge2$, exceeding $2r_3(m)$ at length $2m+2$ forces $r_3(m-1)=r_3(m)$ and $r_3(m+1)=r_3(m)+1$. [Lean endpoint theorem](EndpointJump.lean)

## Constructions closed under digit permutations

Among subsets of $[0,3^m)$ that contain every ternary digit permutation of each member, the greatest three-term-progression-free size is asymptotic to $2^m$. The proof constructs progressions with prescribed digit counts to bound the total size of all compatible digit families. For every fixed radix $b$, the corresponding exponential growth rate is $\lceil b/2\rceil$. [Ternary asymptotic and checks](digits/TernarySymmetry.md) · [General radix bound](digits/PermutationInvariant.md)
