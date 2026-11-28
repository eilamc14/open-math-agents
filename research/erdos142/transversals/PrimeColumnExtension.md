# The mixed van der Waerden number with two more colors than the prime length

For every prime $p>3$,
$$
 w_2(p;p+2)=p(p-1)+3,\qquad r_p\bigl(p(p-1)+3\bigr)=(p-1)^2 .
$$
This independently checks Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi. An earlier public proof by hrishikeshio also uses column extension and credits Deldor14's finite cases. [Prior release](https://github.com/hrishikeshio/mixed-van-der-waerden-proofs/tree/v1.0.0/conjecture-4-2) Their Theorem 4.2 placed the mixed van der Waerden number between $p(p-1)+3$ and $p(p-1)+5$. We give an elementary argument for every prime $p\ge251$ and finite exhaustive checks for the smaller primes. [Original conjecture and Theorem 4.2](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

A short proof below gives a uniform extension. A further argument now gives the larger range in the [near-square theorem](NearSquarePlateau.md). For every fixed $0<c<1$ and all sufficiently large primes $p$,
$$
 r_p\bigl(p(p-1)+t\bigr)=(p-1)^2
 \qquad\left(0\le t\le c\sqrt{p/\log p},\quad t\in\mathbb Z\right).
$$
The previous argument gave the range $t\le c'\sqrt p/\log p$ for $c'<1/2$. The extension uses a progression ending at the first missing site of a column. Both formulas concern lengths near the square of a growing prime. Erdős #142 asks for asymptotic growth at fixed progression length. [Previous plateau argument](PrimePlateau.md)

## Hitting sets and rows

A hole is a deleted point. A set of holes meets all $p$-term progressions precisely when its complement contributes a candidate for $r_p$. For $N=p(p-1)+t$ label the sites $0,\ldots,N-1$ by row and column, writing a site as $ip+b$ with $0\le b<p$. There are $p-1$ full rows and a tail of $t<p$ sites. Deleting column $p-1$ in the full rows and the entire tail uses $p-1+t$ holes. Every positive step less than $p$ visits all columns in a $p$-term progression. A step of $p$ reaches the tail; larger steps cannot fit. For $t=0$ the full rows themselves prove optimality. In particular the construction at $t=2$ allows a coloring with $p+1$ singleton colors and a progression-free last color.

Suppose instead $1\le t<p$ and at most $p+t-2$ holes suffice. Each full row needs one hole. At most $t-1$ additional holes are available, counting the tail. A consecutive run of singleton rows therefore has length at least $(p-t)/t$. In any $q$ full consecutive rows, every residue modulo $q$ needs a hole: their $pq$ sites partition into $q$ disjoint $p$-term progressions.

## A common column on one run when $t=3$

For $p\ge29$ put $L=\lfloor(p-1)/3\rfloor$. This equals $\lceil(p-3)/3\rceil$ for these primes. Choose $L$ consecutive singleton rows, write their column indices as $b_i$, and put $a_i=b_i-b_{i+1}$ for the $m=L-1$ drops. The drops are nonnegative since a gap greater than $p$ between successive holes leaves a full progression of step one. Their sum is at most $p-1$. Comparing adjacent windows of $q$ singleton rows gives $b_{i+q}\equiv b_i\pmod q$. Thus $j-i\mid a_j-a_i$ whenever $i<j$.

A given positive drop $a$ occurs at most $a+1$ times. For $d=p-a$ all $d$ residue classes have to appear since $pd\le N$. There are at most $p+1-d=a+1$ repeat occurrences after the first hole in each class. Each pair at distance $d$ uses a distinct repeat occurrence, its right endpoint.

For $p\ge251$, consecutive singleton holes must differ modulo two and modulo three, by the corresponding full-row windows. Two singleton holes two rows apart must also differ modulo three. Hence every drop is even, no drop equals $p\bmod 3$, and two adjacent drops cannot sum to $2p\bmod 3$. The two allowed residues are $0,-p$. Using both would give exactly the excluded sum. Thus all drops agree modulo six. Since $m\ge(p-6)/3$, their minimum is at most three. A positive minimum must be two; at most three drops would then equal two, all others at least eight. This gives total at least $8m-18>p-1$. There is a zero, and all positive drops are multiples of six.

If $A$ is the smallest positive drop, the number of zeroes is at least $m-(p-1)/A$ and at most $2\tau(A)$: positive distances to an occurrence of $A$ divide $A$ and each distance occurs at most twice. For $A=6,12$ the lower bounds are respectively $(p-11)/6>8$ and $(3p-23)/12>12$. For $A\ge18$ the lower bound is at least $(5p-35)/18>4p/15\ge4\sqrt p\ge2\tau(A)$. This contradiction shows that every drop is zero.

For the 44 primes from 29 through 241, the [finite run checker](vertical_seed.cpp) exhausts possible drop sequences. It chooses an index attaining the minimum, assigns the other drops subject to the sum, divisibility and multiplicity bounds above, and checks a further necessary condition. Two holes $h$ rows apart with total column drop $u$ are separated by $ph-u$. For any $h<q\le L$ they fit in a window of $q$ singleton rows, so $q\nmid ph-u$. The search excludes every nonzero sequence, in 102,095 visited states. In particular the entire longest singleton run lies in one column, since consecutive length-$L$ subruns overlap.

## Propagating that column

Say $h$ consecutive full rows already have a hole in column $b$. They may also have other holes. If $x$ is the column-$b$ site in the next row, consider for each $1\le d\le h$ the progression ending at $x$ with step $d$, pointing back into the known rows. Its length is $p$ and it fits. Reflect the full rows for extension in the other direction. Since $d<p$, only $x$ can have column $b$. If $x$ is intact, all these progressions must therefore meet holes off that column. At most $t$ such holes are available in the known rows and the candidate row combined: one baseline hole in the new full row and at most $t-1$ extras. For a tail site there are at most $t-1$ off-column holes after all full rows have been covered.

An off-column hole serving step $d$ has a positive distance $\Delta$ from $x$ divisible by $d$ and at most $(p-1)d$. Consequently $\operatorname{lcm}(1,\ldots,h)\le(ph)^t$ if all the steps can be hit. This follows by taking the product of the distances and applies to any fixed number $h$ of neighboring known rows. [Lean divisibility lemma](ColumnExtension.lean)

For $t=3,\ p\ge251$ already $h=L$ contradicts this inequality. Indeed $\operatorname{lcm}(1,\ldots,h)\ge2^{h-1}/h$: each binomial coefficient in row $h-1$ divides this LCM, by the factorial valuation formula (each prime-power term contributes at most one). The largest coefficient is at least their average. Since $p\le4h$ and $h\ge64$, the elementary inequality $2^{h-1}>64h^7$ suffices. It holds at 64 and persists since $(1+1/64)^7<2$. Therefore the column extends across every full row.

For $29\le p<251$ the [finite extension checker](extend_column.py) tests the same endpoint progressions with $h=\max(L,13)$. For a missing site in a full row one of up to three slots may be assigned a distance at most $p-1$, and the other two distances at most $(p-1)h$. Indeed a hole in the candidate row occupies one slot, and a slot that hits none of the progressions can be given any dummy distance. In the tail only the last two slots are needed. A distance covers exactly the eligible divisors just described. The checker either uses the LCM inequality or exhausts the three divisor masks, allowing repetitions. No cover exists.

The primes 29, 31 and 37 also need a check to grow the initial run to 13. Pad a hypothetical hitting set to exactly $p+1$ holes. Allocate its two excess holes, with repetition, among the full rows and the tail. For every such allocation and every possible column of the longest singleton run, test the two neighboring full rows. If the candidate site $x$ is missing, the known rows supply only their excess slots and every hole of the candidate row is a possible slot. For each slot the checker tries positions off column $b$ against the listed progressions of step less than $p$ through $x$ inside these rows. Rejecting a cover forces $x$ to be a hole. This grows the known interval to length 13 in **every** configuration: 12,615 for $p=29$, 15,376 for $p=31$, and 26,011 for $p=37$.

Once every full row contains column $b$, that column has to continue into the tail if $b<t$, by the same endpoint argument. If $b<t$ the resulting column uses $p$ holes and the other $t-1$ step-$p$ progressions in the tail columns require separate holes. If $b\ge t$ the column uses $p-1$ holes and all $t$ step-$p$ progressions require separate holes. Both contradict the budget.

For $p=5,7,11,13,17,19,23$ the [exhaustive hitting-set search](search.cpp) directly excludes a cover of size $p+1$ at $N=p(p-1)+3$. The [search description](README.md) explains the pruning bound from disjoint progressions within each residue class. This completes the all-prime result. At the preceding length the coloring construction works, so the threshold is exact.

## A wider range of tails

Fix $0<c<1$ and put $T=\lfloor c\sqrt{p/\log p}\rfloor$. For every $1\le t\le T$ there is a singleton run of length $L=\lfloor(p-T)/T\rfloor\sim\sqrt{p\log p}/c$. With $m=L-1$ its nonnegative column drops still have sum at most $p-1$ and index distances divide differences of drops. At most $5p/m=o(m)$ drops are at least $m/5$. Choose one smaller drop in the first fifth and one in the last fifth. They agree because their difference in value is smaller than their distance. Every smaller drop is far enough from one of these two to have the same value. A different drop would have index distances to at least $m-o(m)$ smaller drops dividing the same nonzero integer at most $p$. There are at most $4\sqrt p=o(m)$ such indices. All drops are therefore one constant $a\le(p-1)/m$. If $a>0$ the residue argument above permits at most $t-2+a=O(T)$ pairs with gap $p-a$, whereas the run has $m\gg T$ pairs with that gap and $m/T\to\infty$. Thus the run is vertical.

For extension, use only prime steps $\sqrt p<q\le L$. A single off-column hole cannot serve three distinct such primes. Their product would divide its distance from $x$, but the product exceeds $p$ times the least prime, while the distance is at most $p-1$ times that prime. The prime number theorem gives
$$
 \pi(L)-\pi(\sqrt p)\sim \frac{2}{c}\sqrt{p/\log p}>2T
$$
for sufficiently large $p$. The at most $t$ off-column holes cannot serve these steps. Extension through all full rows and the final tail argument now apply uniformly.

## Reproducing the finite checks

From this directory, compile the two C++ programs with a C++17 compiler and run the standard-library Python checker.

```sh
c++ -O3 -std=c++17 vertical_seed.cpp -o /tmp/prime-vertical
/tmp/prime-vertical
python extend_column.py
c++ -O3 -std=c++17 search.cpp -o /tmp/prime-holes
printf '5 23 6\n7 45 8\n11 113 12\n13 159 14\n17 275 18\n19 345 20\n23 509 24\n' | /tmp/prime-holes
```

The fourth output field of the last program is zero for each prime. As an independent check of the two difficult intermediate cases, a SAT encoding conditioned on the vertical seed gave UNSAT certificates at 29 and 31. A project-local Lean executable checked the LRAT traces (1,022,999 and 1,668,880 actions respectively). The proof above uses the short Python checker for these cases. The entire all-prime argument has not been formalized in Lean.
