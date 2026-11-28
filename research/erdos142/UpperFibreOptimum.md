# The best possible upper band above the signed lower polygon

Fix the lower band \(L\) of CubeJerry and Deldor14's signed polygon in \(\mathbb T^2\). Consider measurable blocks \(S\) with no upward primary midpoint, meaning that \(2s_y=s_x+s_z+1\) is forbidden in a torus progression \(x+z=2y\). Assume each horizontal fibre, up to a null set of heights, has a bounded measurable midpoint-convex height with strict inequality for distinct angular endpoints. The angular height can vary with the fibre.

If the lower band is fixed, the supremum of the total area is exactly
\[
A=(17-6\sqrt2)/28 .
\]
The upper band may be redesigned at every height and its fibres may be disconnected measurable sets. More generally put \(D=|L\setminus S|\) and \(E=|(S\cap\{s<1/2\})\setminus L|\). Then \(|S|\le A+4D+E\). In particular, any improvement in limiting area by a fixed amount requires changing a positive area of the lower band. The problem of determining \(r_3(N)\) itself remains open. [Signed polygon and integer construction](ParallelFibres.md)

## Capacity of a pair of angular intervals

For a measurable circle set \(T\) supporting a bounded measurable strict midpoint-convex height, there exists a reflection \(x\mapsto c-x\) with \(|T\cap(c-T)|=0\). To prove this, discard the null set above the essential supremum \(M\) of the height; midpoint inequalities persist on the remaining set. Choose centres of height approaching \(M\) and pass to a subsequence of their doubles converging to \(c\). The overlap is continuous in \(c\) by translation continuity in \(L^1\). If its limit is positive, a positive measure of endpoints at each such centre must have height within twice the centre's error of \(M\). Thus a positive measure of points attain \(M\). At any such point as centre, strictness rules out all reflected endpoint pairs except the finitely many diagonal solutions. Its double supplies the required reflection. The empty and null cases are immediate. The same proof works when strictness has only finitely many exceptional endpoint differences. In particular \(|T|\le1/2\).

If \(B\) is a union of at most two open circular arcs, the **exact** maximum measure of any such subset of \(B\), with arbitrary holes allowed, is
\[
\operatorname{cap}(B)=|B|-\frac12\min_c |B\cap(c-B)|.
\]
The upper bound follows because a subset with zero reflection overlap omits at least half of the overlapping mass of \(B\). To attain it fix a minimizing \(c\), put \(h=c/2\), and compare \(1_B(h+t)\) with \(1_B(h-t)\) for \(0<t<1/2\). The difference takes values in \(\{-1,0,1\}\). Its total variation with a zero appended at each end is at most four: each change, including at the two fixed points of the reflection, charges a boundary point of \(B\) with multiplicity. Thus after zero values are ignored its sign changes at most once. A choice between \(h+t\) and \(h-t\) with at most one switch can retain every pair having only one member in \(B\), plus one point from every pair with both. Omitting its finitely many boundaries leaves the asserted measure.

The selector itself is a semicircle or, up to rotation and reflection, \((0,a)\cup(1/2,1-a)\). In the latter case fold each arc to its offset \(p\) from its left endpoint. On a same-branch endpoint pair the modular midpoint, if present, has folded coordinate equal to the ordinary mean. For mixed endpoints their two offsets sum to less than \(1/2\), and the folded midpoint exceeds their mean by \(1/4\). The bounded decreasing convex height \((1-p)^2\) therefore has strict midpoint defect for distinct endpoints. An open semicircle uses the ordinary quadratic height. Intersecting with \(B\) preserves the inequalities.

The two-arc hypothesis matters. Remove an interval of radius \(\eta<1/12\) about \(1/4\) from \((0,1/2)\) and add one of the same radius about \(3/4\). This three-arc set has measure \(1/2\) and is its negative's complement up to endpoints. Every orbit through the added interval under translation by \(1/3\) consists of three points in the set. Each is a midpoint of the others, so strictness requires deleting at least \(2\eta\) area by averaging over these orbits.

## Which slices can gain area?

Use \(b,R,G,J,V,r,l\) as in the [original polygon](WeightedTorusShell.md), let \(k(u)=b(R-u)\), \(g(u)=b(G-u)\) for \(u<G\), and \(c_0=r(1/2)\). At lower height \(0<u<R\) the original interval is \((-l(u),r(u))\), of width \(w_u=1/2-k(u)\). At \(R<u<1/2\) its width is \(1/2\). With the lower band fixed, the upper fibre at \(1/2+u\) must avoid both that interval and its half-turn, by taking a lower point as both endpoints of an upward midpoint. Thus for \(u<R\) the two possible arcs have coordinates \(t=r(u)+\xi\) and \(t=r(u)-1/2+\xi\) with \(0<\xi<k(u)\). Call their occupied offset sets \(P_u,N_u\). At \(u>R\) there is no upper mass.

For \(u<J\), restrict \(P_u\) temporarily to \((0,c_0)\) and \(N_u\) to \((g(u),k(u))\). The capacity formula on this pair of arcs gives the original upper width
\[
h_*(u)=\tfrac12-b(J-u)/2.
\]
The exact check expresses the translated arcs as \((0,c_0)\) and \((1/2+g,1/2+g+bG)\). Their reflection overlap is piecewise linear in \(c\) with knots at sums of arc endpoints modulo one. For these finitely many candidate axes, all overlap expressions are affine in \(u\) between the crossings of two translated endpoint sums. Checking the five resulting primary knot values gives the upper bound on every intervening interval. The original arcs attain the stated widths. [Exact capacity and pairing checker](two_arc_capacity.py)

On \(J<u<V\) the old width is \(1/2\), so there is no gain. On \(V<u<G\) restricting \(N_u\) to \((g,k)\) leaves at most the old width \(h_*=2k-g\). On \(G<u<R\) the old polygon occupies both whole possible arcs.

## Pairing a gain with a forced loss

For \(0<u<J\) let \(e_P\) be the positive part of the excess of the largest occupied positive offset over \(c_0\), and \(e_N\) the positive part of \(g\) minus the smallest occupied negative offset. Use suprema and infima, with zero overshoot for an empty arc. Relative to the old width, any positive gain is at most \(e_P+e_N\) and at most \(1/2-h_*(u)\). Pair \(u\) with the tail offset \(v=u+1/4\) and take the lower height \(a=2v-1/2-u=u\). The constants give
\[
e_P+e_N\le k(u)-c_0+g(u)=2k(v),\qquad 1/2-h_*(u)\le w_a .
\]

A positive endpoint with overshoot \(e\) has angular value \(r(u)+c_0+e\). To have an upward midpoint at \(1/2+v\) with offset \(\zeta\), its partner at lower height \(a\) would need angle \(r(a)+2\zeta-e\) modulo one, because \(2r(v)-r(u)-r(a)=c_0\). This forbids \(\max(0,(e-w_a)/2)<\zeta<e/2\) in **each** tail arc. A negative endpoint with overshoot \(e\) has angle \(-l(1/2+u)-e\); the corresponding forbidden interval is the reflection of that interval across the middle of \((0,k(v))\). This follows by writing the doubled angular coordinate of the tail midpoint as \(1-2l(v)-2(k(v)-\zeta)\). The two end strips are disjoint since \(e_P+e_N\le2k(v)\). Taking limits of occupied endpoints, the total forced loss at \(v\) is at least
\[
\min(e_P,w_a)+\min(e_N,w_a)\ \ge\ \min(e_P+e_N,w_a).
\]
It covers the gain at \(u\).

For \(V<u<G\) only \(e_N\) is needed. Use \(v=u+1/5\), \(a=u-1/10\). Here \(0<a<R\), \(e_N\le g(u)\le2k(v)\), and \(1/2-h_*(u)\le w_a\). The same upper-end argument pays the gain. Both maps have derivative one; their image intervals \((1/4,1/4+J)\) and \((1/5+V,1/5+G)\) are disjoint subsets of \((G,R)\). Integrating pairs therefore charges no tail area twice. [Lean checks for the capped loss inequality and disjointness](TailCharge.lean)

## Missing lower points

Let \(d(s)\) be the amount missing from the original lower interval at height \(s\). At most \(2d(s)\) upper measure can lie outside its two nominal allowed arcs, since any other such point is still an upward midpoint of a retained lower point used twice. Discard these upper extras first, costing at most \(2D\). For an actual overshooting endpoint the implied lower angle runs affinely through the original lower interval with derivative of absolute value two in the tail offset. Missing lower partners can release at most \(d(a)/2\) in each tail arc for this charge. Thus the first pairing loses at most \(2d(a)\) in its combined two charges and the second loses at most \(d(a)\). Integration costs at most another \(3D\), even where the two ranges of lower partner heights overlap. The upper area is consequently at most the old upper area plus \(5D\). Adding the actual lower area \(|L|-D+E\) proves the stability estimate. Changes on a null set of primary heights do not affect these integrations.

The untrimmed original polygon attains the area bound under the fibre hypotheses: use the single-fibre angular height from the signed construction, omitting all knot lines. Same-branch nonconstant pairs have nonzero angular difference, and a distinct antipodal pair with equal folded offsets has a strict mixed carry. The trimmed polygons also approach \(A\) with the quantitative block energy needed for the integer construction.

As a separate geometric check, retaining both the original lower cells and the original tail at \(G<u<R\) forces upper points below \(G\) into the stated restricted arcs by the primary midpoint rule alone. Under these stronger retention hypotheses, any added lower points lie at heights \(R<s<1/2\), where the old lower width already equals the fibre cap. [Exact retained-tail check](anchored_envelope.py)
