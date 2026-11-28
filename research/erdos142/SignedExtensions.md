# Local extensions of the signed two-dimensional polygon

Let \(P_\varepsilon\) be the trimmed signed polygon of the [weighted-shell proof](WeightedTorusShell.md). Work in representatives \((s,t)\in[0,1)\times[-1/2,1/2)\). An upward primary midpoint is a torus midpoint with \(2s_y=s_x+s_z+1\). For every measurable \(S\supseteq P_\varepsilon\) admitting a bounded measurable height with nonnegative midpoint defect, strict for distinct endpoints, assume that \(S\) has no upward primary midpoint. Then
\[
\lim_{\varepsilon\downarrow0}\sup_S |S|
= A_* = \frac{17-6\sqrt2}{28}.
\]
This concerns enlargements of the given polygon that preserve the upward exclusion. The trims are nested, so the heights for the sequence in the weighted-shell proof restrict to any fixed positive trim.

## The geometric remainder

Use the limiting open polygon pieces \(P_i\) of the signed construction, omitting their edges. If all \(P_i\) are present, each forbidden new point is either an upward midpoint of two old points or an endpoint with an old upward midpoint and an old second endpoint. In lifted coordinates the corresponding forbidden sets are
\[
\bigcup_{i,j,k} \frac{P_i+P_j+(1,k)}2,
\qquad
\bigcup_{i,j,k} \bigl(2 P_i-P_j+(-1,k)\bigr).
\]
It suffices to use \(-2\le k\le2\) in both unions, from the range of the angular representatives. Replacing open pieces by their closures changes these finite unions only on polygon boundaries. The interior of a Minkowski sum of full-dimensional convex polygons is the sum of their interiors.

Exact polygon subtraction over \(\mathbb Q(\sqrt2)\), outside the old polygon and both forbidden sets, leaves seven positive-area pieces. One lies at \(R\le s\le1/2\), with area \(-3/98+(113/4704)\sqrt2\). The other six have total area \(-61/196+(353/1568)\sqrt2\). Of these, two are in the positive angular half and four in the negative half. Write \(u=s-1/2\), let \(g=b(G-u)\), and use the folded coordinate
\[
w=2(t-r(u))\quad(t\ge0),\qquad w=2(t-r(u))+1\quad(t<0).
\]
The checker verifies at the vertices, and hence throughout those six pieces,
\[
0\le u\le V,\qquad \frac12+g\le w\le\frac12+2g .
\]
The two positive-angular pieces also satisfy \(u\ge J\). The height argument uses these placements.

## Excluding the upper remainder at positive trim

Fix an interior point of an upper remainder piece, away from the finite horizontal breakpoints and the displayed boundary lines. Write \(w\) for its folded coordinate. On its primary fibre the untrimmed upper lobes have folded intervals \((0,W)\) and \((2g,U_e)\), where
\[
U_e=\tfrac12+g,\qquad W=U_e-2(f-v)_+>\tfrac12,
\qquad 0<2g<\tfrac12 .
\]
These formulas follow from the signed widths on \(0<u<V\). If the new point is positive-angular, \(u>J\) ensures \(W=U_e\). Trim the old lobes to \((\delta,W-\delta)\) and \((2g+\delta,U_e-\delta)\), with \(\delta=2\varepsilon\). For sufficiently small \(\varepsilon\) the primary slice and the overlap of the old lobes survive.

On that overlap the two angular representatives with the same folded coordinate differ by a half-turn. Taking either as both endpoints and the other as midpoint forces equality of their heights. The height therefore gives one function \(\phi\) on the common folded interval \((\delta,U_e-\delta)\). Within each lobe, ordinary midpoints give midpoint convexity and strictness for distinct endpoints. Bounded midpoint-convex functions are convex in the interior. Convexity on the two overlapping intervals gives convexity on their union, and strictness on each lobe gives strict convexity on the union.

Put \(w_-=2\delta\) and \(w_0=1/2+2\delta\). Take old endpoints from the two lobes both at folded coordinate \(w_0\) and a positive-lobe midpoint at \(w_-\). The folded difference from the average is \(-1/2\), which is compensated by the positive midpoint's angular half-turn in the unfolded equation. Thus \(\phi(w_-)\le\phi(w_0)\). Convexity now gives \(\phi(v)\le\phi(w_0)\) for \(w_-\le v\le w_0\), and strict convexity gives \(\phi(v)>\phi(w_0)\) for \(w_0<v<U_e-\delta\).

For the new point, \(U_e<w<1/2+2g\). Choose a small fixed \(\eta>0\) and take old negative and positive folded endpoints
\[
w_2=2g+\eta,\qquad w_1=2w-1-w_2.
\]
For sufficiently small \(\eta\) both are strictly between zero and \(1/2\), and remain in their old lobes and above \(w_-\) at small enough trim. Their folded mean is \(w-1/2\), so the new point is a torus midpoint, whichever angular half contains it. Its height is at most \(\phi(w_0)\). On the other hand, the new point and the old point at \(w_0\) in its own lobe have an ordinary midpoint at \(c=(w+w_0)/2\). For small enough trim, \(w_0<c<U_e-\delta\), and that midpoint is in the same old lobe. The new point's height is at least \(2\phi(c)-\phi(w_0)>\phi(w_0)\), a contradiction.

These choices work uniformly on any compact subset of the indicated open strata. The inequalities \(0<u<V\), \(U_e<w<1/2+2g\), and separation from the primary breakpoints give a positive margin on a compact subset. One can choose \(\eta\) first and then a sufficiently small upper bound on the trim. Each contradiction uses finitely many ordinary or modular midpoint relations at the given primary height, together with convexity of the old fibre.

## The limiting area

The bounded-height condition caps any measurable angular fibre at \(1/2\) in measure. Indeed, suppose a fibre \(E\) has measure greater than \(1/2\) and let \(M\) be its essential supremum of height. Discard the null set with values above \(M\). At a centre with height above \(M-\eta\), the set of potential first endpoints \(E\cap(2y-E)\) has measure at least \(2|E|-1\). The weak height inequality forces each endpoint to have height above \(M-2\eta\). Sending \(\eta\) to zero gives a positive-measure set attaining \(M\). A centre there has a pair of distinct endpoints of height at most \(M\), contradicting strictness.

On the lower remainder's primary range, the untrimmed old lower fibre has width exactly \(1/2\). Its trimmed width is \(1/2-2\varepsilon\) away from the primary seam and breakpoints. The measure of any added points in that remainder therefore tends to zero by the fibre cap and integration, allowing an extra \(O(\varepsilon)\) area near the primary seam. Each upper remainder is exhausted, up to null boundary lines, by compact subsets of its open strata. The preceding contradiction rules out every such compact subset once the trim is sufficiently small.

Finally, the upward exclusion sets formed from the trimmed pieces increase to the open forbidden sets used in the checker as the trim decreases to zero. Away from the old polygon and the seven remainders, any allowed point lies in the difference between the limiting and trimmed forbidden sets, up to null edges. The measure of this difference tends to zero by continuity from below. Therefore the area outside the old polygon tends to zero uniformly over the admissible extensions. The signed trimmed polygons themselves have area tending to \(A_*\). Their strictness for distinct endpoints also follows from the base-energy argument in [Fiber44Lower.md](Fiber44Lower.md).

## Perturbing the primary height

The same area ceiling holds if the primary height is allowed to vary on both the old and new points. Retain the bounded strict height hypothesis above. In place of the upward exclusion, suppose a second real function \(h\) satisfies \(2h(y)\le h(x)+h(z)\) at all torus midpoints in \(S\). After rescaling by a positive factor and adding a constant, it is enough that \(|h(x)-s_x|\le\eta\) on \(P_\varepsilon\), for some \(\eta<1/8\). There is no closeness condition on the rest of \(S\).

For almost every point \(q\) outside \(P\), the checker finds old points \(y,z\) with \(q+z=2y\) on the torus and \(s_q+s_z=2s_y\) in real representatives. It does this by subtracting all the polygons \(2P_i-P_j+(0,k)\) and the original pieces from the tile. The remainder has zero area. Also, for almost every \(q\), some old \(x,z\) satisfy \(2q=x+z\) on the torus, by the [full-measure sumset calculation](ThreeDimensionalBlock.md#why-the-full-planar-polygon-cannot-simply-be-kept-below). These witnesses can be taken in open pieces: polygon edges and the preimages of the convolution's exceptional segments have area zero. Hence for almost every such \(q\) both witnesses persist in every sufficiently small trim. The exceptional area at positive trim tends to zero independently of the choice of heights or extension.

If \(q\in S\) has both witnesses, the ordinary endpoint witness gives \(h(q)\ge s_q-3\eta\). The centre witness gives \(h(q)\le s_q+1/2+\eta\), since the real primary carry is at most one. If \(q\) is an upward centre with two trimmed old endpoints, then \(h(q)\le s_q-1/2+\eta\). If \(q\) is an endpoint with an upward trimmed old centre and a second trimmed old endpoint, then \(h(q)\ge s_q+1-3\eta\). In either case the two bounds are inconsistent when \(4\eta<1/2\). This excludes both geometric forbidden sets outside an exceptional region of vanishing area. On the remaining seven pieces the previous fibre arguments use only the strict height. They give the asserted ceiling. The threshold \(1/8\) is sufficient; this argument does not establish optimality.

## Allowing holes anywhere in the polygon

Let \(S\) be measurable and admit the bounded measurable strict height above, and set \(d=|P\setminus S|\). Suppose either the ordinary upward primary exclusion holds or the preceding weak primary height satisfies \(|h-s|\le\eta<1/8\) on \(P\cap S\) after normalization. There is a constant \(C\) depending only on the polygon such that
\[
|S\setminus P|\le C\sqrt d .
\]
In particular, retaining all but a vanishing area of the polygon forces any gain to vanish, even if the removed set intersects every horizontal fibre.

For the geometric exclusions, each old-point witness locus is the affine image of a pair of closed source polygons, with fixed scalar coefficients on the two input points. Fix one interior pair and balls of radius \(r>0\) inside its two polygons. Contract the image polygon toward that pair's image by the factor \(1-h_0\). Every point in the contracted image has a witness with both source points at least \(r h_0\) from their polygon edges, by interpolating its preimage with the interior pair. Vary the first source point in a ball of radius \(c h_0\) and vary the other by the fixed inverse scalar needed to preserve the image. The first point's membership in the deleted set rules out at most \(d\) area of choices. The other point rules out at most a constant times \(d\) by the area change under this scalar map. Thus every contracted image has surviving witnesses when \(h_0>C_0\sqrt d\). The discarded strips have total area \(O(h_0)\) since there are finitely many polygons and relevant integer translations. This applies to both upward roles, to the ordinary endpoint coverage, and to the old-pair centre coverage used with a perturbed primary height. One may use finitely many lifted copies of the unit tile in this argument. The capacity bound on the lower residual gives at most \(d\) of additions there, by integrating the missing old fibre lengths.

For an upper residual point use its earlier folded coordinate \(w\), write \(L=1/2+g\), and take mesh size \(h_0=1/(2n)\). Exclude the strips of width \(6h_0\) at \(w=L\) and \(w=1/2+2g\), of total area \(O(h_0)\). All coordinates below refer to the mesh \(w+h_0\mathbb Z\). Choose \(a=w-jh_0\) in \([2h_0,4h_0)\) with \(j\equiv n\bmod 2\), and take \(b_0=a+1/2\). Then \(c=(w+b_0)/2\) is on the mesh, \(b_0<c<L\), and \(b_0\) belongs to both lobes. Here and below take \(h_0\) sufficiently small compared to the fixed positive minimum of \(g\), \(1/2-2g\), and \(W-1/2\) on the strip. Choose \(w_2\) on the mesh in \([2g+4h_0,2g+5h_0)\), and put \(w_1=2w-1-w_2\). The two excluded strips ensure \(a<w_1,w_2<b_0\); \(w_1\) belongs to the positive lobe and \(w_2\) to the negative. The old point at \(c\) belongs to the same lobe as the proposed new point: for a positive new point the polygon checker gives \(u\ge J\), where \(W=L\).

Test whether every copy in an old lobe of every mesh point from \(a\) to \(c\) still belongs to \(S\). Every such test translates the proposed point at fixed primary coordinate by \(i h_0/2\), possibly with an angular half-turn. Only \(O(1/h_0)\) integer offsets occur. Thus the candidates failing any test have total area \(O(d/h_0)\), even though the endpoints of the tested mesh segment vary with the candidate.

For a candidate passing the tests, the two copies agree in height wherever they overlap, by the two antipodal midpoint relations. Each triple of consecutive mesh points fits in one old lobe since their overlap has length bounded away from zero. The common mesh heights therefore have strictly increasing successive differences. The negative mixed carry from the two copies at \(b_0\) gives \(\phi(a)\le\phi(b_0)\). The discrete inequalities now give \(\phi(w_i)\le\phi(b_0)<\phi(c)\) for \(i=1,2\). The mixed endpoints \(w_1,w_2\) force the proposed height to be at most \(\phi(b_0)\), whereas its midpoint \(c\) with the old point \(b_0\) in its own lobe forces it to exceed \(\phi(b_0)\). This contradiction eliminates the passing candidates. [Lean proof of the finite mesh inequality](FibreMesh.lean)

The resulting bound is \(O(h_0+d/h_0+d)\). For small positive \(d\) choose \(1/(2n)\) between \(2C_0\sqrt d\) and \(4C_0\sqrt d\). For \(d=0\) let \(n\) grow; for larger \(d\) the unit area bound suffices. This proves the stated estimate.

Run the exact check from the project root.

```sh
./project-env python research/erdos142/signed_extensions.py
```
