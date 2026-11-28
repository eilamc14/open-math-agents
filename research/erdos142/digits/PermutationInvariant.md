# How large can a permutation-invariant radix construction be?

Write every integer in $[0,b^m)$ with exactly $m$ base-$b$ digits, including initial zeros. Let $S_b(m)$ be the greatest size of a three-term-progression-free set that contains every digit permutation of each of its members. Write $h=\lceil b/2\rceil$. For every fixed integer $b\ge2$,
$$
                   \lim_{m\to\infty} S_b(m)^{1/m}=h .
$$
In particular, allowing arbitrary unions of digit histograms does not increase the exponential rate beyond what one histogram on the first $h$ digits can attain. For even base there is also a uniform version. Along any sequence of even bases $b=o(m)$,
$$
                   \log S_b(m)=m\log(b/2)+o(m).
$$
The bases may be fixed in this assertion. The unrestricted extremizer in Erdős #142 can distinguish digit positions. In fact at each fixed base the unrestricted maximum is $b^{m-o(m)}$ by Behrend. The limits above concern symmetry under all position permutations.

Salem and Spencer used a single histogram in an integer construction. Elsholtz, Klahn and Lipnik gave a balanced-column criterion for equal-frequency digit sets in a direct power of a finite cyclic group. In integer radix notation each column can transfer a carry to the next position. We use an adjacent pair of digits to cancel the carries and preserve the histogram. [Salem and Spencer](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/3ap-salem.pdf) · [Elsholtz, Klahn and Lipnik, §4](https://doi.org/10.1007/s10623-022-01145-w) · [Behrend and subsequent integer lower bounds](https://arxiv.org/abs/2406.12290)

In base three the exact first-order answer is $S_3(m)\sim 2^m$. The proof controls progressions between different histograms. [Ternary asymptotic](TernarySymmetry.md)

## A progression with three identical histograms

Suppose $D\subseteq\{0,\ldots,b-1\}$ has more than $h$ digits. It contains an adjacent pair $c,c+1$, since at most $h$ sites in the $b$-vertex path can be pairwise nonadjacent. We will construct three distinct integers in arithmetic progression, using only digits in $D$ and the same number of copies of each digit in each integer.

For $b=2q$, pigeonholing the $q$ pairs $\{a,a+q\}$ gives an antipodal pair in $D$. In the following array each row is one word, read from least to most significant digit.
$$
\begin{array}{c|cccc}
 x&a&c+1&a+q&c\\
 y&a+q&c&a&c+1\\
 z&a&c&a+q&c+1
\end{array}
$$
The two low columns have defects $x_i+z_i-2y_i=-b,+b$ respectively. The two digits immediately above them have defects $+1,-1$, cancelling both carries. The shared histogram uses one copy each of $a,a+q,c,c+1$, counting overlaps. Finally $z-x=b(b^2-1)>0$. [Lean verification](../AnagramCarry.lean)

For odd $b$, each $y\in D$ has a pair of distinct digits $a_y,z_y\in D$ with $a_y+z_y=2y\bmod b$. Indeed $D\cap(2y-D)$ has at least $2|D|-b\ge3$ elements, and $y$ is the only fixed point of the reflection. Form a directed graph with the two outgoing edges from $y$ to these endpoints. Choose a terminal strongly connected component. On it the walk that chooses either edge with probability $1/2$ has a positive stationary distribution with rational entries. For instance, stationarity and normalization have a unique solution there, and their coefficients are rational. Clearing denominators gives positive integer weights $w_y$ satisfying $2w_y=\sum_{v:\,y\in\{a_v,z_v\}}w_v$.

Use $w_y$ copies of each oriented column $(a_y,y,z_y)$ and $(z_y,y,a_y)$. All three rows now have the same histogram, by stationarity. The ordinary defect of a column is $bt$ with $t\in\{-1,0,1\}$. Equal row digit sums imply that the sum of the $t$ is zero, so there are equally many positive and negative carries. Above each column insert a new column of digits, as follows.
$$
\begin{array}{c|ccc}
 t & X & Y & Z\\ \hline
 +1&c&c+1&c+1\\
 -1&c+1&c&c\\
 0 &c&c&c
\end{array}
$$
The defect of the inserted column is $-t$. The two-digit block therefore satisfies the ordinary integer midpoint equation. Joining all the blocks preserves this equation. Every positive-negative pair of inserted columns gives one $c$ and one $c+1$ to each row. Thus the histograms still coincide. Some low digits of the endpoint words differ, so uniqueness of radix expansion makes the progression nonconstant. The exact checker constructs and evaluates witnesses using integer tree counts. [Python checker](anagram_witness.py)

## Counting all allowed words

For fixed $b$, take $C_b$ to be the largest multiplicity of any one digit in our witnesses for the finitely many $(h+1)$-digit alphabets. If at least $h+1$ distinct digits occur at least $C_b$ times in a word, its histogram contains an entire witness histogram. Append the same unused digits as more significant digits in all three words. All three then lie in the permutation orbit, which disqualifies the orbit. Hence at most $h$ digits are frequent, and at most $b(C_b-1)$ positions contain any of the remaining digits. With $b$ fixed, choosing the frequent alphabet, the exceptional positions, and their values gives
$$
                         S_b(m)\le h^m\,m^{O_b(1)}
$$
for $m\ge2$.

For a lower bound, use digits $0,\ldots,h-1$. An integer midpoint equation on such words holds in each coordinate because both digit sums are at most $2h-2<b$. On one histogram the three sums of squared digits agree. Summing the coordinatewise midpoint identity for squares forces the endpoint words to agree. The largest histogram has at least $h^m/(m+1)^h$ words. A sharper lower bound uniform in $b,m$ follows by taking an entire level of the sum of the squared digits. There are at most $1+m(h-1)^2$ possible levels. Each is permutation-invariant and the same squares argument proves progression-freeness.

For even $b$, the four-digit witness gives $C_b\le2$. Choose the frequent alphabet in at most $2^b$ ways and allow at most $b$ positions for digits occurring only once. For $b\le m/2$ this gives
$$
 \frac{h^m}{1+m(h-1)^2}
 \le S_b(m)\le h^m\,2^b\sum_{j=0}^{b}\binom{m}{j}2^j .
$$
The logarithm of the upper overhead is $O(b\log(em/b)+\log(m+1))$, which is $o(m)$ when $b=o(m)$. The lower overhead has logarithm $O(\log(m+1))$ in this range. This proves the uniform assertion. It leaves open radix constructions in which the base grows exponentially in the number of digits, as in the optimization of Behrend’s bound.

For $b=2$ the exact answer is $S_2(m)=m$ for $m\ge2$. A weight between $2$ and $m-2$ permits padding the four-digit witness. The only remaining layers consist of zero, the powers of two, their reflections about $(2^m-1)/2$, and $2^m-1$. The powers of two form a progression-free layer of size $m$. They conflict with zero via $(0,1,2)$ and with $2^m-1$ via $(1,2^{m-1},2^m-1)$. For $m\ge3$ the two large layers conflict via $(1,2^{m-2},2^{m-1}-1)$, and reflection treats the other endpoint conflicts. For $m=2$ the two large layers coincide. The two singleton layers together have only two points.

The radix theorem and counting argument are written proofs. The Lean file checks the carry cancellation and the explicit ordered progression in every even base. The Python checker independently evaluates the resulting integers and compares the three digit histograms on every minimal oversized alphabet in bases 2 through 11.
