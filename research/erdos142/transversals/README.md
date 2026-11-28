# Five finite cases of the mixed van der Waerden conjecture

Let a hole be an integer removed from an interval to hit every positive-step arithmetic progression of length $p$. For the five primes below, at $N=p(p-1)+3$ the smallest hitting set has exactly $p+2$ holes. Taking complements gives the corresponding values of the Erdős extremal function.

| $p$ | $N$ | Minimum holes | $r_p(N)$ | Search calls excluding $p+1$ holes |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 113 | 13 | 100 | 207,632 |
| 13 | 159 | 15 | 144 | 683,488 |
| 17 | 275 | 19 | 256 | 4,110,757 |
| 19 | 345 | 21 | 324 | 9,249,956 |
| 23 | 509 | 25 | 484 | 32,404,173 |

These computations verify Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi at these five primes. Their mixed van der Waerden number $w_2(p;p+2)$ is the first interval length at which $p+1$ holes cannot hit every $p$-term progression. Each of the first $p+1$ colors can occur at most once, so the points colored with one of them are exactly the available holes. The authors' table covers progression lengths through 10. [Original conjecture and table](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

## Explicit construction at the two lengths

In the one-based interval of length $p(p-1)+t$, with $t=2$ or $3$, remove the positive multiples of $p$ and the last $t$ points. This removes $p-1+t$ points. Every progression with step smaller than $p$ meets a multiple of $p$. A progression of step $p$ starts at one of the first $t$ points and ends at one of the last $t$. Larger steps cannot fit for the primes in the table. At $t=2$ this construction proves feasibility with $p+1$ holes. At $t=3$ it gives the matching $p+2$ upper bound.

## Exhaustive lower bound

The search uses the zero-based interval $[0,N)$. It lists selected holes in increasing order. For each step $d$ and residue $r$ modulo $d$, store the last position of the first unhit $p$-term progression in that residue. Initially this deadline is $r+(p-1)d$. After selecting $x$ it becomes $x+pd$ in the residue of $x$. A deadline at least $N$ means that residue is finished.

The next hole must be at or before the earliest outstanding deadline or the progression ending there will be missed. Every possible next site between the previous hole and that deadline is considered. For a deadline $e<N$, the progressions ending at $e,e+pd,e+2pd,\ldots<N$ are disjoint. Summing their counts across the residues of a fixed step gives a lower bound on further holes. The program prunes a candidate only when one such lower bound exceeds its remaining budget. When all deadlines reach $N$, every progression has been hit. This accounts for every possible placement of an increasing list of holes.

Build and run from this directory. Columns are progression length, interval length, hole budget, feasibility (zero or one), and recursive calls.

```sh
c++ -O3 -std=c++17 search.cpp -o /tmp/mixed-ap-search
printf '11 113 12\n13 159 14\n17 275 18\n19 345 20\n23 509 24\n' | /tmp/mixed-ap-search
```

## Independent SAT check

The SAT encoding has a Boolean variable for each hole and one clause for each arithmetic progression. Auxiliary variables record lower bounds on the count in each prefix. The final unit clause forbids reaching the budget plus one. Any admissible set of holes extends to a satisfying assignment by using its actual prefix counts. Conversely the implications force the relevant count variable true whenever the number of holes reaches that count.

CaDiCaL 2.1.2 independently returned UNSAT for all five budgets in the command above. Lean 4.33.1's executable LRAT checker verified the respective refutations in 15,396, 34,313, 72,911, 81,794 and 241,722 certificate actions. These checks certify the generated Boolean formulas. The translation to arithmetic progressions is the encoding argument above. To reproduce from a writable copy of this directory with the project's Python and Lean active, run the following example. CaDiCaL uses exit status 20 for UNSAT.

```sh
python encode.py 11 113 12
cadical --lrat k11-n113-b12.cnf k11-n113-b12.lrat
lean --run CheckLRAT.lean k11-n113-b12.cnf k11-n113-b12.lrat
```

The same equality holds across a growing interval of offsets $t$ for all sufficiently large primes. [Uniform theorem and proof](PrimePlateau.md)
