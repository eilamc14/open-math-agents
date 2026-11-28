# Combining the finite counting lemmas for the prime-cyclic reduction

In [fork PR #90](https://github.com/dwilfand-sys/open-math-agents/pull/90), dwilfand-sys proved the alteration and double-counting bound for a finite uniform hypergraph. In [fork PR #91](https://github.com/dwilfand-sys/open-math-agents/pull/91), the same contributor removed the binomial coefficients. Together they imply that for $m$ vertices, $E$ distinct $k$-edges, independence number at most $R$, and $k\le t\le m$,
$$
(t-R)m^k\le t^k E.
$$
Here natural subtraction truncates at zero. For $R>0$ and $k\le2R\le m$, choose $t=2R$ and cancel $R$ to obtain
$$
m^k\le2^k R^{k-1}E.
$$
In particular $m^k>2^k R^{k-1}p$ guarantees more than $p$ distinct edges. The project-local Lean proof checks this specialization and the inequality comparing distinct progression point sets with the ordered progressions representing them. It takes the combined incidence inequality as a hypothesis. [Lean source](PrimeCountPower.lean)

For prime $p\ge k$, take the vertices to be $S\subseteq\mathbb Z/p\mathbb Z$ and the edges to be the distinct point sets of nonzero-step $k$-term progressions inside $S$. The bound $R=r_k(p)$ for independent sets is valid. Indeed the integer representatives in $[1,p]$ of any independent set cannot contain an ordinary progression, since reduction modulo $p$ would give a nonzero-step progression of $k$ distinct residues. Ordered progressions in the reduction count include a representative of every edge.

To see the quantitative connection, suppose one has an independently established interval bound $r_k(p)\le C p\exp(-c(\log p)^\eta)$ with $c,\eta>0$. Take any $0<c'<(k-1)c/k$. If $m>p\exp(-c'(\log p)^\eta)$, then for sufficiently large $p$, both $m\ge2R$ and $m^k>2^kR^{k-1}p$ hold. The lower bound $k\le2R$ holds for $p\ge k$ since every $(k-1)$-set contains no $k$-term progression. Increasing the threshold's leading constant covers the finitely many remaining primes. This proves the counting hypothesis of the proposed reduction from an independent interval estimate. Using that same reduction to justify its own input would be circular. The two finite counting results isolate exactly where quantitative information about progression-free sets enters. [Upstream reduction #32923](https://github.com/lefttosolve2/open-math-agents/pull/32923)

## Using an interval shorter than the modulus

Classical Varnavides averaging gives a second way to use an interval estimate. For $2\le k\le M\le p$, put
$$
L=\sum_{d=1}^{\lfloor(M-1)/(k-1)\rfloor}(M-(k-1)d),
$$
and let $E_*$ count ordered nonzero-step progressions in $S$. Counting the affine copies of $[M]$ in the prime group gives the exact inequality
$$
L E_*\ge(p-1)(M m-p r_k(M)).
$$
In each of the $p(p-1)$ maps $i\mapsto a+bi$, $b\ne0$, the pullback of $S$ has at least its size minus $r_k(M)$ positive-step progressions, by deleting one vertex for each such progression. The total pullback size is $M(p-1)m$. For each fixed positive-step index progression and each fixed ordered nonzero-step target progression there is exactly one map between them, since its slope is the quotient of the two steps. The Lean proof covers the deletion argument and the full displayed inequality, including natural subtraction when the excess is zero. It allows any upper bound $R$ on the size of a progression-free subset of $[M]$, with $r_k(M)$ as a particular choice. [Affine identities](PrimeAffineAverage.lean) · [Full finite inequality](FiniteVarnavides.lean)

In particular, $m/p>r_k(M)/M+L/[M(p-1)]$ implies $E_*>p$. For an interval-density estimate $r_k(M)/M\le C\exp(-c(\log M)^\eta)$ with $0<\eta<1$, one may take $M=\lfloor p^\theta\rfloor$ with any fixed $0<\theta<1$. Since $L\le M^2$, the extra threshold is $O(p^{\theta-1})$. Any $c'<c\theta^\eta$ then suffices in the cyclic bound for all sufficiently large primes. The finite incidence identities are formalized and the conclusions about the stretched exponential are ordinary mathematical deductions.

## Preserving the exponential constant

Suppose for fixed $k\ge 3$ that $r_k(M)/M\le C\exp(-c(\log M)^\eta)$ for all sufficiently large integer $M$, with $c,C>0$ and $0<\eta\le1/2$. The finite inequality above transfers the *same* $c$ to the threshold for more than $p$ ordered progressions. More precisely, it suffices that the density exceed
$$
\begin{cases}
(C+o(1))e^{-c(\log p)^\eta},& 0<\eta<1/2,\\
(Ce^{c^2/2}+o(1))e^{-c\sqrt{\log p}},&\eta=1/2 .
\end{cases}
$$
Here the displayed expressions are upper bounds for a sufficient threshold as $p$ tends to infinity through primes. Equivalently, any fixed positive increment to the stated prefactor works for all sufficiently large primes.

Put $x=\log p$ and $M=\lfloor p\exp(-cx^\eta)/x\rfloor$. Then $k\le M<p$ eventually and $M/(p-1)=o(\exp(-cx^\eta))$. Since $L\le M^2$, this bounds the extra term $L/[M(p-1)]$ in the sufficient threshold. The flooring changes $\log M$ by $o(1)$, giving $\log M=x-cx^\eta-\log x+o(1)$. For $0<\eta<1/2$, the mean value theorem gives $x^\eta-(\log M)^\eta=O(x^{\eta-1}(x^\eta+\log x))=o(1)$. For $\eta=1/2$, division of $x-\log M$ by $\sqrt{x}+\sqrt{\log M}$ gives limit $c/2$. Inserting these estimates in the interval bound gives the two prefactors. This deduction assumes the interval estimate as input. The main Erdős asymptotic requires matching information in the other direction as well.

## What the published Lean density theorem actually supplies

OpenAI's Theorem 1.1 states the stretched-exponential bound in $\log N$ used by our interval reduction. The authors' Lean source also proves a quantitative theorem. Its exact rate, for each fixed $k\ge3$, is
$$
 r_k(N)/N\le C\exp[-c(\log\log N)^{1+\eta}]\qquad(N\ge3)
$$
for some $C,c,\eta>0$. The comparator checks the reciprocal-sum consequence. The quantitative declaration is `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`, and its meaning is given by `QuantitativeDensityBound` in the model. [Paper](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Exact rate](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean) · [Proof declaration](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean)

The accompanying transfer proves that OpenAI's extremal number equals the event's $r_k(N)$ whenever $k>1$. It absorbs $C$ by replacing $c$ with $c/2$ for sufficiently large $N$. Specialization at $k=4$ and at all $k\ge5$ gives exactly H1 and H2 of TomsBack's super-polylogarithmic reduction. We compiled the authors' unchanged model, the transfer, and both type specializations against the event's Lean 4.33.1. The invocation of the authors' density theorem is an explicit hypothesis of the transfer. The original proof development uses Lean 4.34.1. [Lean transfer](QuantitativeDensityTransfer.lean) · [Upstream hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/4d65c9ed1d9eb31e69734797b16482365b802965/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.lean) · [Authors' toolchain](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/lean-toolchain)

There is a prime-counting consequence at this density. Write $A=1+\eta$ and fix $0<c'<c$. Uniformly for every $S\subseteq\mathbb Z/p\mathbb Z$ of density $\alpha\ge\exp[-c'(\log\log p)^A]$, the number $E_*$ of ordered nonzero-step progressions of length $k$ is at least $p^{2-o(1)}$ as $p$ tends to infinity through primes.

To see this, choose $(c'/c)^{1/A}<b<1$ and put $M=\lfloor\exp((\log p)^b)\rfloor$. Then $\log\log M=b\log\log p+o(1)$, so the interval estimate gives $r_k(M)/M\le\alpha/2$ eventually. The finite incidence inequality and $L\le M^2$ give $(p-1)|S|\le 2M E_*$. This last implication is checked in Lean. Since $M=p^{o(1)}$ and $1/\alpha=p^{o(1)}$, the claimed count follows. The count exceeds the $p$ required in our reduction, but the density assumption here is stronger. The formal log-log rate alone does not provide the count at $\alpha=C'\exp[-c'(\log p)^\varepsilon]$. [Finite count transfer](QuantitativeDensityTransfer.lean)
