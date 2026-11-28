# Comparing progression-free subsets of an interval and a prime cyclic group

Let $r_k(p)$ be the maximum size of a subset of $[0,p-1]$ with no nonconstant integer $k$-term arithmetic progression. Let $c_k(p)$ be the analogous maximum in $\mathbb Z/p\mathbb Z$, where a nonzero step is forbidden. Reading a cyclically free set in the interval always gives $c_k(p)\le r_k(p)$. We obtain the following comparisons.

* For primes $p\ge k\ge5$, $40c_k(p)+2\ge21r_k(p)$. This improves the factor $1/2$ from using one half of the interval at every length.
* For fixed $k\ge5$ the ratio is at least $7/12-o(1)$ along good dyadic ranges whose union has logarithmic density one. The assertion applies to every prime in those ranges.
* As $k\to\infty$, the ratio tends to one uniformly over **all** primes $p\ge k$, with error $O(k^{-1/2})$.

The growing-length result follows from a quantitative bound for hitting cyclic progressions that cross the cut. Say a cyclic progression *wraps* if its canonical representatives, in progression order, fail to form an ordinary integer progression. There are absolute constants $C,c>0$ such that for every sufficiently large $k$ and every prime $p\ge k$, some set of at most $Cp/\sqrt{k}$ residues contains at least $c\sqrt{k}$ terms of **every** wrapped $k$-term progression. Fox and Hunter proved a robust hitting lemma of density $4\varepsilon$ and hit fraction $\varepsilon/4$ for $k>3^{1/\varepsilon}$. Our construction gives loss and hit fraction of order $1/\sqrt{k}$, independently of $p$. The pass from a small hitting set to a relative bound on sparse extremizers is made separately below. [Fox–Hunter, Lemmas 2.4, 2.10 and 2.13](https://arxiv.org/html/2606.02541v1#S2)

## An explicit five-term mask

Take $p$ odd and $M=\lfloor(2p-1)/3\rfloor$. Retain all $0\le x\le(p-1)/2$ and one parity class of the remaining $x\le M$. This set has size $7p/12+O(1)$. Every cyclic progression of length at least five in it lifts to the integers.

Reverse the sequence so its step has representative $1\le d<p/2$. A wrapped sequence has both increments $d$ and $d-p$. The latter requires $d\ge p-M$. Since $3M<2p$, both $2d$ and $2(p-d)$ exceed $M$. Increments must alternate. Among five consecutive points there are two sources of a downward step separated by exactly two indices. Both sources are at least $p-d>p/2$. Their integer difference is $2d-p$, which is odd. They cannot both belong to the selected parity class. This also applies if the descent was first seen outside the initial five terms, since the two increments alternate along the entire path once $d\ge p-M$. [Lean alternating-step proof](rectifying/WrappedProgression.lean) · [Lean parity obstruction](rectifying/FiveAddedParity.lean)

## Why a single mask stops at half for three and four terms

For an odd prime $p\ge5$, every subset $S$ of size greater than $(p+1)/2$ contains **each** of its points as an interior term of some cyclic four-term progression in $S$. To see this, fix $x\in S$ and partition the other $p-1$ residues into the pairs $P_d=\{x-d,x+d\}$ indexed by nonzero $d$ up to sign. There are more fully occupied pairs than empty pairs, since $|S|-1>(p-1)/2$. The map $P_d\mapsto P_{2d}$ permutes the pairs. Some fully occupied $P_d$ therefore has an occupied element in $P_{2d}$. Together with $x$, these elements form one of the progressions $(x-d,x,x+d,x+2d)$ and $(x-2d,x-d,x,x+d)$. The four terms are distinct.

Take $x$ whose canonical representative is least. No nonconstant integer progression supported on $S$ can have that least point as an interior term. Thus any universal rectifying mask has size at most $(p+1)/2$ for four terms. Taking the three consecutive terms centered at $x$ gives the same conclusion for three terms. The interval $[0,(p-1)/2]$ attains equality in both cases. The upper bound even holds if each residue is assigned a distinct integer by an arbitrary map and one requires every ordered cyclic progression to become an integer progression under that map. Choose $x$ of least assigned value in the same argument. Lean verifies the sharp canonical bound and its attainment for every odd modulus using ordered modular midpoint identities. [Lean four-term bound](rectifying/FourMask.lean)

## An upper bound on five-term masks

For primes $p>34$, every five-term rectifying mask $S$ satisfies $35|S|\le24p+341$. In particular the best limiting mask density lies between $7/12$ and $24/35$ (using lower and upper limits if necessary).

Choose the integer $q$ nearest to $p/4$, so $4q=p+\sigma$ with $\sigma=\pm1$. For each translate $x$, sample the 35 residues $x+iq$ with $0\le i<35$. For indices $i=j+4t$ of the same residue class modulo four, the sampled points move by $\sigma$ as $t$ increases. At most $\lfloor(34-j)/4\rfloor$ starting translates put a cut in that unit-step walk. Summing over $j$ leaves at most 31 exceptional translates.

On all other translates, an index progression $i,i+d,\ldots,i+4d$ has endpoint difference $\sigma d$ in canonical representatives. If $4\nmid d$ those endpoints cannot be joined by four equal integer increments. The sample positions belonging to a rectifying mask must therefore avoid all 114 such five-term index progressions. An exact finite check shows that at most 24 of the 35 positions can be kept and exhibits a local set of 24. Each residue occurs in 35 translates. Counting the exceptional translates with the trivial bound of 35 yields $35|S|\le24p+11\cdot31$. This bounds a universal mask, while a subset chosen specifically for an interval extremizer may be larger. [Exact finite certificate](rectifying/check_five_upper.py)

## From the mask to an all-scales bound

Let $R=r_k(p)$ and $A$ be an interval extremizer. Denote by $m$ the number of its points in $[p-1-M,M]$. Choose a mask as above or its reflection $x\mapsto p-1-x$ with equal probabilities, and choose the retained parity uniformly. Every point survives with probability at least $1/2$, rising to at least $3/4$ throughout the middle interval. Consequently $4c_k(p)\ge2R+m$. [Lean mask averaging](rectifying/MaskCount.lean) · [Lean proof of cyclic freeness](rectifying/MaskFree.lean)

Write $q=\lfloor p/3\rfloor=p-1-M$. Both outer intervals have length $q$, so $R\le2r_k(q)+m$. Independently a whole interval of $\lceil p/2\rceil$ points rectifies, which gives $c_k(p)\ge r_k(\lceil p/2\rceil)$. To compare these scales, put $G=\lfloor(n-1)/3\rfloor$ and $V=\lfloor n/2\rfloor-G$ for $n\ge2$. In an interval of length $\lfloor3n/2\rfloor$ place extremizers of lengths $n,V$ separated by $G$ empty sites. Any crossing progression has step $d\ge G+1$, so it uses at most one point of the short block since $V\le G+1$. It would need four points in the long block, impossible because $3d>n-1$. Also $n\le6V+1$, by integer division modulo six. Covering $[n]$ by six intervals of length $V$ and at most one extra point gives
$$
6r_k(\lfloor3n/2\rfloor)+1\ge7r_k(n).
$$
It follows for $q\ge2$ that $12c_k(p)+2\ge7(R-m)$. Combining with the first inequality yields $40c_k(p)+2\ge21R$. For $p=k=5$, any four of the five residues give a cyclically free set, and $r_5(5)=4$. [Lean interval growth bound](rectifying/ShortAppend.lean)

For the good-scale improvement, use any one of the masks of size $7p/12+O(1)$. Average translations of a length-$L$ interval extremizer against it in the integers. Some intersection contains at least $|S|r_k(L)/(L+p-1)$ points, and is cyclically free after being read in the mask. On the good dyadic ranges for the weighted interval theorem, a length $L\gg p$ with $p/L=o(1)$ has density $(1+o(1))r_k(p)/p$. This gives the stated ratio. The fixed-$k$ result concerns all primes in these ranges, while the $21/40$ estimate requires no restriction on the range. [Weighted restriction and good scales](FractionalColoring.md)

## A hitting set when the progression length grows

Throughout this argument take $k$ sufficiently large, $B=\lfloor\sqrt{k}\rfloor$, $H=8B$, and $m_0=\lfloor p/B\rfloor$. Include the seam $I=[0,m_0-1]\cup[p-m_0,p-1]$ in the hitting set. Give each representative $x$ the label
$$
\left(\lfloor Hx/p\rfloor,\ x\bmod Q\right),\qquad
Q=\prod_{\ell\le4B\ {\rm prime}}\ell^{\lceil\log k/\log\ell\rceil}.
$$
The elementary bound $\pi(y)\ll y/\log y$ gives $\log Q\le\pi(4B)\log(4Bk)=O(B)$. The same labels are used at every point of the group.

**A repeated label forces many seam visits.** Write a wrapped progression as $x_i=(x_0+id)\bmod p$ for $0\le i<k$, with $1\le d<p$. Suppose the labels at $i<j$ agree. Put $t=j-i$ and $\Delta=x_j-x_i$. Then $|\Delta|<p/H$ and $Q\mid\Delta$. Write $td=sp+\Delta$, let $g=\gcd(t,s)$, and reduce $s/t=a/b$, with $t=gb$. We consider the possible reduced denominators.

1. If $2\le b\le4B$, a prime $\ell\mid b$ divides neither $a$ nor $p$. It therefore does not divide $bd-ap=\Delta/g$. But $Q\mid\Delta$ forces $\ell^{\lceil\log k/\log\ell\rceil}\mid g$, contradicting $g\le t<k$. [Lean divisibility proof](rectifying/CloseReturn.lean)
2. If $b>4B$, divide the path into consecutive blocks of $b$ terms, discarding the final incomplete block. Within any full block its normalized positions differ from a translated grid of mesh $1/b$ by errors $l\Delta/(pt)$, $0\le l<b$. The errors all have the same sign and absolute value less than $1/H$. The seam contains the normalized open arc $(-m_0/p,m_0/p)$ on sampled sites. Shrink that arc by $1/H$ on the side towards which errors point. Its length is at least $1/B-1/(8B)$, as $m_0\ge p/(2B)$. Every full grid has at least $7b/(8B)-1\ge b/(2B)$ points in the shrunken arc. Since $b\le k$, at least $k/(2b)$ full blocks fit. There are at least $k/(4B)$ seam visits.
3. If $b=1$, $d/p$ differs from an integer by less than $1/(8B)$. Reverse the progression if needed, so $0<d<p/(8B)\le m_0/4$. The small-step balanced-interval estimate of Fox and Hunter gives at least $k|I|/(4p)\ge k/(4B)$ visits to $I$ because the path wraps. [Fox–Hunter, Lemma 2.13(ii)](https://arxiv.org/html/2606.02541v1#S2.SS2)

Thus every wrapped progression with fewer than $k/(4B)$ seam visits has $k$ distinct labels. This is a statement about its full ordered path, including visits inside the seam.

**Only finitely many label sequences need to be hit.** For a fixed $p$, write $u=x_0/p$, $v=d/p$. Every value $\lfloor H(u+iv)\rfloor$ determines both the spatial bin (modulo $H$) and the integer carry $\lfloor u+iv\rfloor$ (quotient by $H$). On $[0,1)^2$, the boundaries of these floors for $0\le i<k$ consist of $O(H k^2)$ straight lines. Their arrangement has $O((Hk^2)^2)$ relatively open faces of all dimensions, including edges and vertices. Indeed each new line has at most one intersection with each earlier distinct line and cuts at most that many plus one existing regions. The floors are constant on each face. Once the carries and $x_0,d\bmod Q$ are specified, $x_i\bmod Q$ is fixed as well. The number of label sequences is therefore at most $Q^2 O(H^2k^4)=\exp(O(B))$, uniformly in $p$.

Select each label independently with probability $\rho=C_0 B/k$ for a sufficiently large absolute constant $C_0$. A path with distinct labels receives a binomial number of hits of mean $k\rho$. The probability of fewer than $k\rho/2$ is at most $\exp(-k\rho/8)$. By a union bound the probability of failure on any of these patterns is less than $1/4$. The compulsory seam covers the remaining wrapped paths with the required number of hits. For any fixed set $A$ of representatives, the expected counts selected by random labels in the whole group and in $A$ are $\rho p$ and $\rho|A|$. With positive probability both are at most four times their expectations and all the pattern conditions hold, by Markov's inequality. This proves the robust hitting bound, with $A$ available for a separate weighted cost estimate.

## Controlling the cost inside an extremizer

Take $|A|=r_k(p)$. The seam deletes at most $2r_k(m_0)$ of its points. To compare this with $r_k(p)$, put $t=\lfloor p/(2m_0)\rfloor$. In $[0,p-1]$ place $t$ copies of an interval extremizer of length $m_0$ at offsets $2m_0j$, $0\le j<t$. A second difference of three consecutive low digits has absolute value less than $2m_0$. Thus every progression in the union projects to ordinary progressions in both the low and high digits. A nonconstant high-digit progression cannot have $k$ terms since $t\le B<k$. A progression with constant high digit is forbidden by the choice of the low digits. Hence $t r_k(m_0)\le r_k(p)$, where $t\ge\lfloor B/2\rfloor$.

After also deleting the randomly selected labels, $A$ retains at least $(1-2/t-4\rho)r_k(p)$ points. Every remaining cyclic progression would lift to the integers, where $A$ forbids it. This gives $c_k(p)/r_k(p)=1-O(k^{-1/2})$ uniformly. A cyclically free digit set $D$ modulo $p$ can also be combined with any interval progression-free $E$ via $D+pE$. Reduction modulo $p$ first forces the low digit to be constant, then division by $p$ rules out a nonzero step in the high digits. This comparison and the product construction still leave the numerical asymptotic for fixed $k$ and growing $p$ open.

The finite bound $21r_k(p)\le40c_k(p)+2$ is checked end to end in Lean. The theorem constructs an actual subset of $\mathbb Z/p\mathbb Z$ and rules out every nonzero step. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The growing-length estimate includes a Lean proof of the divisibility obstruction and written proofs of the grid count and probabilistic construction. [Finite comparison theorem](rectifying/IntervalCyclic.lean)

For a Lean 4.33.1 environment with Mathlib and the upstream reduction `OMAReductions.R_Erdos142_erdos_142_variants_lower_R3` on `LEAN_PATH`, add a fresh object directory to the front of that path. Compile the following files in order with `lean -DwarningAsError=true -o <objects>/<module>.olean <source>`. Start with [PartitionDeficit](PartitionDeficit.lean), then compile `WrappedProgression`, `FiveAddedParity`, `MaskFree`, `MaskCount`, `ShortAppend`, and `IntervalCyclic` from the `rectifying` directory. For the divisibility obstruction, compile `RepeatedStep` followed by `CloseReturn` in the same directory. Compile `FourMask` independently for the sharp four-term bound.

The exact Python scripts check the five-term obstruction and both types of possible label collision. [Five-term check](rectifying/check_five.py) · [Collision check](rectifying/check_collisions.py)
