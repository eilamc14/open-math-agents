# An exact prime-length plateau below the square

For every sufficiently large prime $p$ and every integer $t$ with $0\le t\le p\exp(-6\sqrt{\log p})$,
$$
 r_p\bigl(p(p-1)+t\bigr)=(p-1)^2 .
$$
In particular, for every fixed $\varepsilon>0$ the range includes all $t\le p^{1-\varepsilon}$ for sufficiently large $p$. For $t\ge1$ the equivalent mixed van der Waerden threshold is $w_2(p;p+t-1)=p(p-1)+t$. The number of largest progression-free subsets is exactly $(p-t)p^t+t p^{t-1}$ for $t\ge1$, and $p$ for $t=0$. The progression length grows here. The fixed-length asymptotic requested by Erdős #142 remains open.

The case $t=3$ is Maran–Reddy–Sharma–Tripathi Conjecture 4.2. An earlier release by hrishikeshio gives an all-prime proof of that case and credits Deldor14 for finite certificates. The proof here adapts Samuel Korsky's argument for hitting sets on a full square. On the shorter interval one direction escapes Korsky's capacity bound. We show that it forces a full column of marks and determine the exact minimum number of marks from the tail. [Original paper, §4](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Earlier all-prime release](https://github.com/hrishikeshio/mixed-van-der-waerden-proofs/tree/v1.0.0/conjecture-4-2) · [Korsky, §§2–3, version 2](https://arxiv.org/html/2606.01780v2#S3)

## The shortened board

Set $N=p(p-1)+t$ and number the sites from zero. A mark is a site chosen to hit progressions. The board has $p-1$ full rows of $p$ sites and a final row of $t$ sites. Mark the last column of each full row and every tail site. Steps smaller than $p$ visit every column; steps equal to $p$ reach the tail; larger steps cannot fit. Every indicated $t$ is eventually less than $p-1$, so the last column has no tail site. This uses $p-1+t$ marks. At $t=0$ the disjoint full rows give optimality.

To classify the extremizers, let $S$ hit all progressions with at most $p+t-1$ marks, including the case $t=0$. It has at least $p-1$ marks, one in each full row. Put $Q=\lfloor\exp(2\sqrt{\log p})\rfloor$. We have $t\le p/Q^3$. All implicit constants below are absolute, including over the successive iterations.

For each stride $d$, list the board in its $d$ residue chains. Partition each chain into blocks of $p$ sites and a remainder. The number $F$ of full blocks satisfies $pF\ge N-d(p-1)$, whence $F\ge p-d$. Each block needs a mark. Thus there are at most $t+d$ marks beyond the first per full block, including all remainder marks. There are at most $t+d$ nonsingleton blocks and $t+2d$ maximal runs of singleton blocks. At most $O(Q(t+d))$ marks lie outside singleton runs of length at least $Q$.

Korsky's affine rigidity lemma applies to these runs. One may fill the deleted tail through $p^2-1$ with additional marks solely for application of that lemma. Each old run of full blocks remains part of a run on the square, and its locations are unchanged. Since $Q\gg(\log p)^{12}$, every such run has common difference $de$ with $p-2p/Q\le e\le p$. The integer $e$ is odd by comparing two consecutive singleton blocks modulo two in chain coordinates. For $e<p$ the shortened board still contains $pe$ consecutive sites. Each residue modulo $e$ requires a mark, so any one residue class contains at most $p+t-1-(e-1)\le 2p/Q+t$ marks. For $e=p$ this argument need not hold. [Korsky, Lemmas 2.1–2.2](https://arxiv.org/html/2606.01780v2#S2)

## Growing pieces with a capped final size

Initially retain the ordinary singleton runs of length at least $Q$. A piece is a collection of retained marks assigned to a single class modulo its run difference $e$. The intervals between the first and last marks of distinct pieces are disjoint. Set $R=\lceil4p/Q\rceil$ and start with minimum piece size $M=Q$. Let $D$ be the count of discarded marks. Initially $D=O(Q(t+1))=O(p/Q)$.

Here are the quantitative details needed to use Korsky's matching and joining argument on this board. If the sizes are $m_i\ge M$, let $H_i$ count positions of the assigned class between the endpoints that do not belong to this piece. Write $H=\sum_i H_i$. There are at most $2p/M$ pieces, with disjoint interval lengths totaling at most $p^2$. Dividing by the minimum spacing $p-2p/Q$ and allowing one endpoint per piece bounds $\sum_i(m_i+H_i)\le p+O(p/Q)$. Since $\sum_i m_i=|S|-D\ge p-1-D$, we have $H\le D+O(p/Q)$.

While $M<R$, choose the largest power of two $d\le M/Q$. Then $M/(2Q)<d\le M/Q$ and each assigned spacing is coprime to $d$. Match a retained point when its long singleton run modulo $d$ has the same underlying spacing $e$ as its piece. In an intersection with a different spacing $f$, the distance between common points is at least $\operatorname{lcm}(e,df)\ge dpQ/8$, since $\gcd(e,f)\le |e-f|\le2p/Q$. Within a residue chain the two interval families are each disjoint. Across chains their nonempty intersections number at most $d(2p/M)+t+2d$, and the intersection lengths total at most $dp^2$. Together with the short-run bound this leaves at most
$$
 U=O\bigl(Q(t+d)+dp/M+p/Q\bigr)=O(p/Q)
$$
unmatched retained marks. The last bound uses $M\le R$.

Discard pieces whose missing positions and unmatched marks together number at least $m_i/8$. This costs at most $8(H+U)$ marks. In a remaining piece every residue modulo $d$ occurs at least $\lfloor(m_i+H_i)/d\rfloor\ge m_i/(2d)$ times among its assigned positions. Hence matches occur in more than $3d/4$ residues. Choose a single matched representative per such residue and piece. At a boundary between consecutive pieces on different assigned classes, the two pieces share at least $d/2$ matched residues. In each there must be a nonsingleton block between representatives: if both were in one singleton run its spacing and one representative determine the same assigned class for both pieces. For each residue, distinct boundaries use disjoint intervening blocks by the order of the representatives. The number of changes of assigned class is therefore at most $2(t+d)/d$.

Join consecutive pieces on the same class. Set $M'=\min(QM,R)$ and discard groups with fewer than $M'$ points. This costs at most $(2t/d+3)M'=O(Q^2t+R)=O(p/Q)$. The cap at $R$ handles groups in columns without a capacity bound. Thus $D'\le9D+O(p/Q)$ with an absolute implied constant. The block counts, cap, and exceptional column are the changes to the square-board argument. [Matching and joining on the full square, §3](https://arxiv.org/html/2606.01780v2#S3) · [Lean checks of the block count and error recurrence](PieceGrowth.lean)

After at most $\log p/\log Q+O(1)$ rounds the threshold reaches $R$. At every stage the fraction discarded is bounded by
$$
 O\left(9^{\log p/\log Q+O(1)}/Q\right)
 =\exp\left[-\left(2-\tfrac12\log9+o(1)\right)\sqrt{\log p}\right]
 =o(1/\log p).
$$
In particular some pieces remain. Every final piece is in a column because $R>2p/Q+t$. Apply the missing-position bound once more at the final stage. Since $\sum m_i=(1-o(1))p$, one final column piece of size $m\ge R$ has $H_i=o(m/\log p)$.

## Filling the dense column

The piece consists entirely of marks from the original full-row runs, since joining added no new marks. It spans $m+H_i$ consecutive full rows. At most $H_i+t$ marks within those rows are off its column: reserve one per outside full row and the $m$ piece marks. Let $x$ be a missing column site in the span and face the longer side of the span. For every prime $\sqrt p<q\le m/3$ there is a $p$-term progression of step $q$ with endpoint $x$ pointing into that side. The row distance to the edge is at least $(m+H_i-1)/2$, so it fits. Only $x$ has the piece's column. An off-column mark hitting three such progressions would have distance from $x$ divisible by three distinct primes. Their product exceeds $p$ times the smallest, whereas that progression allows distance at most $p-1$ times its step. Each mark serves at most two primes.

Here $m\ge4p/Q\gg\sqrt p\log p$ and $t/m\ll Q^{-2}$. By the prime number theorem the number of usable primes is $\gg m/\log p>2(H_i+t+1)$ for sufficiently large $p$. This contradicts a missing site, so the column occurs in every row of the span. Repeat the endpoint argument one adjacent full row at a time using the same primes and pointing into the known rows. Now at most $t+1$ off-column marks are available there and in the new row combined. This forces the column across the board, and into the tail if its site exists there.

If the column meets the tail, its $p$ marks and the other $t-1$ disjoint step-$p$ progressions need at least $p+t-1$ marks. If it misses the tail, its $p-1$ marks and all $t$ such progressions give the same bound. Either case reaches the full budget $p+t-1$, proving optimality. At length one smaller the explicit construction uses one fewer mark, proving the mixed threshold for $t\ge1$.

Equality also describes every minimum hitting set. It consists of the entire forced column and exactly one site in each other column reaching the tail. Conversely, every such choice hits all progressions: the full column suffices for steps below $p$, and the individual choices cover step $p$. Two full columns would use at least $2p-2>p+t-1$ marks, so different forced columns give different sets. A column among the first $t$ gives $p^{t-1}$ choices, since each other tail column has $p$ sites. Each of the $p-t$ other columns gives $p^t$ choices. For $t=0$ there are just the $p$ choices of column. Taking complements proves the enumerative assertion.

The sufficiently-large-prime condition matters for the classification. At $p=5,t=1$ direct enumeration finds 24 minimum hitting sets, of which 21 have the column form.

This is a written proof. The companion Lean file checks the two finite estimates indicated above. The application of the published rigidity lemma, the matching argument, and the final use of the prime number theorem have not been formalized here.
