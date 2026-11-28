# Arithmetic-progression incidence in intervals

How many points of an interval can each belong to exactly the same number of arithmetic progressions? For five-term progressions, eight points can tie. For nine-term progressions, twenty points can tie. These are the largest possible ties over intervals of every length.

Ahmed, Dybizbański and Snevily posed two conjectures about point incidence in 2013. The proofs below address their first conjecture in the additive sense illustrated by their examples, and their second for odd progression lengths at least three. See Section 2 of [their paper](https://doi.org/10.37236/3007).

## The maximum eventually has a fixed increment

Use the interval $\{0,\ldots,N\}$, where $N$ is its span. Write $K=k-1$. A progression of length $k$ passes through $x$ in position $i$ exactly when its positive step $d$ satisfies $id\le x$ and $(K-i)d\le N-x$. Let $M(N)$ be the largest number of such progressions through any point.

Take any positive common multiple $L$ of the integers from $1$ to $K$. Then for all sufficiently large $N$,

$$M(N+2L)=M(N)+G,\qquad G=\sum_{i=0}^{K}\frac{L}{\max(i,K-i)}.$$

To see why, move $x$ to $x+L$ in the larger interval. At each position $i$, the maximum permissible step grows by at least $L/\max(i,K-i)$. Thus $M(N+2L)\ge M(N)+G$.

For the other direction, consider a maximizing point and its reflection $N-x$. At a fixed position, the longer side of the progression bounds the sum of the two counts by $N/\max(i,K-i)$. Reflection preserves total incidence. Summing gives $2L M(N)\le NG$. The nonnegative integer $NG-2L M(N)$ is nonincreasing on each residue class modulo $2L$. Each of those finitely many sequences eventually stabilizes, proving the formula. It gives a shift of 24 with gain 20 for $k=5$, and a shift of 120 with gain 94 for $k=7$.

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

The upper bounds come from a finite coloring. For each $b=s+1,\ldots,2s$, adding the indicator $[x\bmod b>N\bmod b]$ makes the contribution of the corresponding position pair nondecreasing. Indeed, after this correction the pair equals $\lfloor N/b\rfloor$ plus the smaller of zero and the difference between the two side bounds of the shorter-position slot. That difference is nondecreasing. Consequently the integer profile

$$F_N(x)=\lfloor x/s\rfloor-\sum_{b=s+1}^{2s}[x\bmod b>N\bmod b]$$

is nonincreasing along any left-half set of equal incidence. Let $L=\operatorname{lcm}(s,\ldots,2s)$. The profile depends only on $N\bmod L$, and translating $x$ by $L$ adds the same constant at every point. An equal-incidence set on this half has diameter at most $s(s+1)-1$ by the preceding proof. After translation its points fit in $0,\ldots,L+s(s+1)-2$.

For each residue of $N$ the checker partitions that entire finite profile into strictly increasing subsequences. A nonincreasing set uses each subsequence at most once. The number of subsequences in each row is at most $f(k)/2$. The explicit examples attain twice this number after reflection.

## Verification

Lean 4.33.1 checks both general theorems, the reduction to finite colorings, every lower-bound example, and the full upper bounds for lengths 3, 5 and 7. The C++17 program constructs and checks every required coloring for all six rows. It also verifies each example independently from the positions of its points. Both files use exact integer arithmetic. [Lean proofs](Incidence.lean) · [Exhaustive checker](incidence_extrema.cpp)

The checked environment used Lean 4.33.1 and the project’s [pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, use `lake env lean -DwarningAsError=true /path/to/Incidence.lean` to reproduce the Lean check.

From the directory containing the C++ checker, run

```sh
c++ -std=c++17 -O3 incidence_extrema.cpp -o incidence_extrema
./incidence_extrema
```

## Other results from the Erdős #142 session

- A 68-point subset of $[1,116]$ avoids every five-term progression. Deleting the last point gives the matching upper bound from Cariboni's published $r_5(115)=67$. The resulting $r_5(116)=68$ extends the cited table by one term. [Lean certificate](Interval116.lean) · [OEIS A003004 table](https://oeis.org/A003004/b003004.txt)
- Starting from @Deldor14's 43-point block, the search found a 44-point block in $\mathbb F_{11}^2$. Its integer heights give progression-free sets of size at least a constant times $44^m/\sqrt m$ in $m$ coordinate pairs. The proof includes all heights and the finite second-moment argument. [Lean certificate](Block44.lean) · [Elsholtz, Proske and Sauermann](https://arxiv.org/abs/2401.12802)

These results were shared for review through LeftToSolve. The parent problem asks for the asymptotic size of progression-free subsets of integer intervals and remains open. Research and formalization used OpenAI Codex with GPT-6.2 Astra on high effort. [Erdős problem #142](https://www.erdosproblems.com/142)
