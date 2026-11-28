# Ternary permutation-invariant sets without three-term progressions

Let $M_m$ be the greatest size of a set of integers in $[0,3^m)$ that is closed under every permutation of the digits of its zero-padded ternary expansions and contains no nonconstant three-term arithmetic progression. Then
$$
2^m\le M_m\le 2^m+O\!\left(2^{H_2(1/3)m}\right),
$$
where $H_2(u)=-u\log_2u-(1-u)\log_2(1-u)$. In particular $M_m/2^m\to1$.

## Reduction to binary digit types

An orbit containing all three digits contains a progression. Reserve one occurrence of each digit in the three least significant positions, putting $021$, $102$, and $120$ there in the usual most-significant-first notation. These are $7,11,15$. Append the same remaining digits at the higher positions of all three words. Thus every orbit in the family has support in at least one of the following three alphabets.
$$
T_j=\{\{0,1\}\text{ words with }j\text{ ones}\},\qquad
B_j=\{\{0,2\}\text{ words with }j\text{ twos}\},\qquad
C_j=\{\{1,2\}\text{ words with }j\text{ twos}\}.
$$
Each type has size $\binom mj$. The pairwise intersections of the three full binary alphabets consist of the all-zero, all-one, and all-two words, respectively. Overcounting those words does not weaken the upper bound.

Taking the full alphabet $\{0,1\}^m$ gives $2^m$ points. Indeed, if $x+z=2y$ in that alphabet, the digit defect at each position is between $-2$ and $2$. Its first nonzero occurrence could not be divisible by three. Hence every digit defect is zero, and a coordinatewise three-term progression in $\{0,1\}$ is constant.

In all carry tables below, columns are read from the least significant position. If a column has defect $\delta_i$, an incoming carry $q_i$, and an outgoing carry $q_{i+1}$, it satisfies $\delta_i+q_i=3q_{i+1}$. A concatenation of blocks starting and ending at carry zero has total defect zero by telescoping after multiplication by $3^i$.

## Two elementary pair incompatibilities

For $1\le j<m$, choose a word $t\in T_j$ with leading digit zero. Then $(t,2t,3t)$ is a nonconstant progression in $T_j,B_j,T_j$, respectively. Reflection $x\mapsto (3^m-1)-x$ exchanges $T_j$ with $C_{m-j}$, and $B_j$ with $B_{m-j}$. Consequently $C_j$ is incompatible with $B_j$ too.

For $1\le j<m$, $T_j$ and $C_{m-j}$ are incompatible. Use the equation $T+C=2T'$ on three representative words. The table lists the digits in the order $(t,c,t')$.

| Column | Digits | Defect | Carry |
|---|---|---:|---|
| Opening | $(1,2,0)$ | $3$ | $0\to1$ |
| Loop | $(0,2,0)$ | $2$ | $1\to1$ |
| Closing | $(0,1,1)$ | $-1$ | $1\to0$ |
| Idle | $(1,1,1)$ | $0$ | $0\to0$ |

Use an opening, $m-j-1$ loops, a closing, and $j-1$ idle columns. Both $T$ words have $j$ ones and the $C$ word has $m-j$ twos. The progression is nonconstant because a $C$ word with at least one two lies strictly above every $T$ word.

## Even types exclude all central $B$ types

Write
$$
J=\bigl\{j\in\mathbb Z:\ \lceil m/3\rceil+2\le j\le \lfloor2m/3\rfloor-2\bigr\}.
$$
This interval is invariant under $j\mapsto m-j$. If $j\in J$ is even and $\ell\in J$, there is a progression whose endpoint types are $T_j$ and $B_\ell$ and whose midpoint type is $B_\ell$. The table lists $(t,u,v)$, where the actual digits are $t,2u,2v$ and the third word is the midpoint. The defect is $t+2u-4v$.

| Column | $(t,u,v)$ | Defect | Carry |
|---|---|---:|---|
| Positive opening | $(1,1,0)$ | $3$ | $0\to1$ |
| Positive closing | $(1,1,1)$ | $-1$ | $1\to0$ |
| Negative opening | $(1,0,1)$ | $-3$ | $0\to-1$ |
| Negative closing | $(1,0,0)$ | $1$ | $-1\to0$ |
| Switch | $(0,0,1)$ | $-4$ | $1\to-1$ |
| Negative loop | $(0,1,1)$ | $-2$ | $-1\to-1$ |

Pairing a positive two-column block with a negative two-column block adds four $T$ ones and two twos in each $B$ word, in four positions. If $j\equiv2\pmod4$, use a positive opening, a switch, and a negative closing for the remaining two $T$ ones and one two in each $B$ word. The base construction uses at most $j+1$ positions and has $j/2$ twos in each $B$ word. There is a negative closing before which to insert $\ell-j/2$ negative loops. Both
$$
j/2\le\ell\quad\text{and}\quad j+1+\ell-j/2\le m
$$
hold on $J$. Fill the remaining positions with zero columns. The $T$ word has at least one one, whereas the $B$ words have no ones, so the progression is nonconstant. By reflection the same conclusion holds for $C_j$ whenever $m-j$ is even.

## The remaining mixed triples

For $j,\ell,h\in J$, if $j$ and $m-\ell$ are odd, there is a progression with endpoint types $T_j$ and $C_\ell$ and midpoint type $B_h$. Here the table gives the actual digits $(t,c,b)$, with defect $t+c-2b$.

| Column | Digits | Defect | Carry |
|---|---|---:|---|
| Positive opening | $(1,2,0)$ | $3$ | $0\to1$ |
| Positive closing | $(1,2,2)$ | $-1$ | $1\to0$ |
| Positive $T$ loop | $(1,1,0)$ | $2$ | $1\to1$ |
| Positive $C$ loop | $(0,2,0)$ | $2$ | $1\to1$ |
| Negative opening | $(0,1,2)$ | $-3$ | $0\to-1$ |
| Negative closing | $(0,1,0)$ | $1$ | $-1\to0$ |
| Negative $T$ loop | $(1,1,2)$ | $-2$ | $-1\to-1$ |
| Negative $C$ loop | $(0,2,2)$ | $-2$ | $-1\to-1$ |

A positive opening and closing contribute counts $(2,2,1)$ of $T$ ones, $C$ twos, and $B$ twos. A negative opening and closing contribute $(0,0,1)$. Every loop contributes one to its $T$ or $C$ label, and a negative loop also contributes one $B$ two.

Set $u=(j+\ell-m)/2$. It is integral under the parity condition. Choose $a=1+\max(u,0)$ positive blocks and $b=1+\max(-u,0)$ negative blocks, so $r=a+b=2+|u|$. Put $h-r$ loops into one negative block and $m-h-r$ into one positive block. Both numbers are nonnegative, since $r\le m/6+2$ and $h,m-h\ge m/3+2$. Label $j-2a$ loops by $T$ and $\ell-2a$ by $C$, in any order and regardless of the carry sign. These quantities are nonnegative. If $u\le0$ then $a=1$, while if $u>0$ they equal $m-\ell-2$ and $m-j-2$. Their sum is exactly $m-2r$, the number of loops. This yields exactly the prescribed counts. The $T$ and $C$ endpoints have distinct values, since one lies below the all-one word and the other above it.

## Counting the chosen types

If no central $B$ type is chosen, $T_j$ and $C_{m-j}$ are incompatible for each $j\in J$, and have equal size. The total central mass is at most $\sum_{j\in J}\binom mj$.

If a central $B$ type is chosen, every chosen central $T_j$ has $j$ odd and every chosen central $C_\ell$ has $m-\ell$ odd. The mixed triple then forbids choosing a central type from both $T$ and $C$. When only $T$ and $B$ occur, $T_j$ and $B_j$ are incompatible and have equal size. When only $C$ and $B$ occur, use $C_j$ and $B_j$ instead. In either case the same central bound follows.

The types outside $J$ have total mass at most $3\sum_{j\notin J}\binom mj$. For $j\le m/3+2$, bound this lower tail by $2^{m/3+2}(1+1/2)^m$, using the binomial theorem with weights $2^{-j}$. Reflection bounds the upper tail equally. This is $O(2^{H_2(1/3)m})$, giving the claimed asymptotic.


The restriction to sets closed under every digit permutation is essential. Applying Behrend’s lower bound at $N=3^m$ gives $r_3(3^m)=3^{m-o(m)}$. This comparison rules out approaching the unrestricted extremum by complete ternary digit histograms. [Integer lower bounds](https://arxiv.org/abs/2406.12290)

The argument above proves the asymptotic on paper. Lean checks the telescoping carry identity, the integer feasibility conditions for the mixed triple, and the final sum over central types under the stated incompatibilities. The local Python checker constructs integer witnesses and tests the digits and midpoint equations directly. [Lean lemmas](TernaryCounts.lean) · [Carry checker](ternary_conflicts.py) · [Other fixed bases](PermutationInvariant.md)
