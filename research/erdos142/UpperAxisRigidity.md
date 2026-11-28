# Why rearranging the exceptional angular slices costs curvature

Consider the upper band in the signed torus construction for the three-term progression-free extremal function. On a compact interval of primary offsets inside \(0<u<J\), any rearrangement inside the original two allowed arcs that loses at most \(\varepsilon\) angular measure on each slice has uniform angular stiffness at most \(O(\varepsilon^2)\) times the height range. This allows arbitrary measurable holes. At exact capacity even a bounded height with qualitative strict angular convexity on each fibre is impossible across the strip. More generally, if the total area is within \(\sigma\) of the optimum and the lower band differs from the original by at most \(\sigma\) in measure, even an arbitrary upper band has uniform angular stiffness at most \(O(\sigma^{2/3})\) times the height range. The conclusion concerns this family of torus constructions. [Parameters and integer lower bound](ParallelFibres.md) · [Two-arc capacity theorem](UpperFibreOptimum.md)

## The reflection is pinned

Subtract the affine rotation \(r(u)\) from each angular coordinate. This preserves all torus midpoint relations with ordinary primary midpoints. The allowed set and its capacity on this strip are
\[
 B_u=(0,C)\cup(l,e),\qquad l=1/2+g(u),\quad g(u)=b(G-u),\quad
 e=l+bG,\qquad h_*(u)=1/2-b(J-u)/2.
\]
For \(K_u(a)=|B_u\cap(a-B_u)|\), the unique minimizing axis on the circle is \(a=l\) for every \(0<u<J\). The earlier capacity formula gives \(h_*=|B_u|-K_u(l)/2\). At the minimizing axis the positive arc \((0,C)\) and the interval \((l,1-bG)\) of the negative arc have no reflected partners in \(B_u\). The two fixed points of reflection are \(m=l/2\) and \(1/2+m\). The first is strictly between \(C\) and \(l\) throughout the open strip.

These facts have a finite exact check. For fixed \(u\), the convolution is affine between the sums of two endpoints modulo one. At an endpoint sum its value is affine in \(u\) between successive coincidences of endpoint sums modulo one. Splitting at the circle cut as well gives four primary intervals. Checking the knots and the midpoint of each open interval verifies the minimum, with equality only at the claimed axis at every interior height. Nonnegative affine differences can vanish at an interior point only when they vanish throughout that interval. On any closed subinterval \(I\subset(0,J)\) this also gives, for a constant \(c_I>0\),
\[
 K_u(a)-K_u(l)\ge c_I\,\|a-l\|_{\mathbb R/\mathbb Z}.
\]
Indeed both sides before the factor are continuous piecewise affine jointly in \((u,a)\). Triangulate their common affine cells. They vanish together, and the minimum of their ratios at vertices with nonzero denominator is positive. Affine interpolation gives the inequality. [Exact axis and interval check](upper_axis_rigidity.py)

Let \(S_u\subset B_u\) have a bounded measurable height satisfying the midpoint inequality, strictly on same-fibre progressions with distinct endpoints except possibly finitely many angular endpoint differences. Write \(M(u)\) for the essential supremum and \(d(u)=h_*(u)-|S_u|\). The set attaining \(M(u)\) has measure zero. At a density point of a positive-measure maximum set there would be a positive measure of symmetric pairs of maxima, contradicting strictness. Discard the null set above \(M(u)\). For any sequence of retained centres with heights tending to \(M(u)\), every limit \(a\) of their doubles has \(|S_u\cap(a-S_u)|=0\). Otherwise continuity of reflection overlap would give a fixed positive measure of endpoints with heights tending uniformly to \(M(u)\), by the midpoint inequality. That would give a positive measure of maxima.

The missing mass outside the overlap \(B_u\cap(a-B_u)\) is at most \(d(u)\), since at least half of that overlap must be missing. The same calculation gives \(K_u(a)-K_u(l)\le 2d(u)\). Thus every such axis is within \(O_I(d(u))\) of \(l\). Shifting a pair of intervals by this distance changes its measure of symmetric difference by \(O_I(d(u))\). In particular only \(O_I(d(u))\) is missing from the two intervals \((0,C)\) and \((l,1-bG)\) combined. For sufficiently small \(d(u)\), centres approaching the supremum must cluster within \(O_I(d(u))\) of \(1/2+m\), since the other fixed point is a uniform positive distance from \(B_u\). [Lean mass inequality](UpperAxisRigidity.lean)

## Midpoints using two nearby primary heights

Assume a single bounded height \(H\) on the strip satisfies, for each progression with ordinary primary midpoint,
\[
 H(x)+H(z)-2H(y)\ge \lambda\,\|2(t_x-t_z)\|_{\mathbb R/\mathbb Z}^2.
\]
Write \(V_H=\sup H-\inf H\) and assume \(\lambda>0\). The angular difference here is in the original angular coordinate. The same-fibre strictness above follows. Fix a closed interval of positive length strictly inside the strip and choose \(\eta>0\) small. At three heights \(u-\eta,u,u+\eta\), suppose each deficit is at most \(c\eta\) for a sufficiently small constant depending only on the fixed interval.

Choose a near-maximal centre with rotated angle \(1/2+m+v\), where \(|v|\le O_I(d(u))+o(1)\). Choose the positive endpoint at rotated angle \(p\) and the negative endpoint at \(1/2+g(u)+2v-p\). These angles obey the required congruence. Vary \(p\) in \((b\eta/3,2b\eta/3)\). Since \(g(u+\eta)=g(u)-b\eta\), the entire parameter window is in the two intervals that must be occupied up to \(O_I(d(u-\eta)+d(u+\eta))\) deletions, if \(c\) is small. The negative trunk has positive length uniformly on the fixed interval. The maps from \(p\) to the two endpoints have slopes of absolute value one, so both endpoints can be chosen retained and below their respective essential suprema. In the original angles the doubled endpoint difference tends to \(\pm2g(u)\) modulo one up to \(O_I(\eta)\), including the change in the affine rotation. Its circle distance stays bounded below. Taking the centre height to the supremum gives
\[
 M(u-\eta)+M(u+\eta)-2M(u)\ge c'_I\lambda .
\]

If the deficit is at most \(\varepsilon\) almost everywhere on the interval, take \(\eta=C_I\varepsilon\). Integrate against a fixed smooth, nonnegative cutoff supported strictly inside the interval and of integral one. Shifting the second difference to the cutoff bounds the integral by \(O_I(V_H\eta^2)\). This proves \(\lambda\le O_I(V_H\varepsilon^2)\). The order is attained for the ordinary trimmed signed polygon by its base height after normalization. [Base height and trimming](WeightedTorusShell.md)

If only the integrated deficit \(D=\int_I d(u)\,du\) is controlled, the same argument gives \(\lambda\le O_I(V_H D^{2/3})\) for sufficiently small positive \(D\). The three deficits exceed the threshold on a union of measure \(O_I(D/\eta)\). Define \(M\) anywhere in the range of \(H\) on empty fibres. The second difference on the excluded heights is bounded below by \(-2V_H\). Taking \(\eta=D^{1/3}\) leaves a positive lower bound on the cutoff mass of the good heights, and bounds \(\lambda/V_H\) by \(O_I(\eta^2+D/\eta)\).

## Qualitative strictness at exact capacity

Suppose the fibres attain capacity almost everywhere on an open interval, \(H\) is bounded and measurable, and all ordinary-primary progressions satisfy the weak midpoint inequality. Assume the same-fibre inequality is strict for distinct endpoints except at finitely many differences per fibre. Then both mandatory intervals are occupied up to null sets, and all near-maximal centres approach \(1/2+m\).

On \((0,C)\) the height at almost every angle equals a convex representative \(f_u\). To see this, the nonnegative second-difference inequality holds for almost every feasible angle and increment by Fubini. Test against nonnegative smooth functions and pass along good increments tending to zero. The distributional second derivative is nonnegative, giving the convex representative. Strictness on almost every chord excludes a constant function. Thus \(f_u(g(u))<M(u)\), since \(g(u)\) lies strictly inside this interval. These values are measurable in \(u\) by local averaging. The representatives have uniformly bounded interior slopes on compact primary subintervals, by boundedness of \(H\). At negative trunk points whose folded angles are also positive-arc points, the two height values coincide almost everywhere. Each point is a modular midpoint of the other point taken twice, so the two weak inequalities give equality.

Use the same endpoint window as above. The negative endpoint has folded angle within \(O(\eta)\) of \(g(u+\eta)\), so its height is at most \(f_{u+\eta}(g(u+\eta))+O_I(V_H\eta)\) outside a null set. In the second difference bound this supplies the lower bound
\[
 M(u+\eta)-f_{u+\eta}(g(u+\eta))-O_I(V_H\eta).
\]
Integrating against the cutoff and taking \(\eta\) to zero gives a strictly positive lower limit, since \(M-f(g)\) is positive almost everywhere. The same integral of the second difference tends to zero. This contradiction proves the qualitative assertion.

## Reversing the overlap creates finite obstructions

There is also a direct test of the proposed three-arc fibre. Write \(f=1-bG\), \(w=(f+e)/2\). Keep \((0,C)\), \((l,f)\) and \((w,e)\). Its length is still \(h_*\), since it exchanges the two halves of the reflected overlap. For \(u\le J/2\) it contains translates of \(\{0,1,2,5,6\}/7\). For \(u\ge J/2\) it contains translates of \(\{0,1,3,4\}/5\). In each case the allowed translations in \((0,1/q)\) contain an interval of length exceeding \(1/100\). Indeed place the first three (respectively two) residues in the positive arc and the last two in the trunk and final arc. The length of the resulting translation window before truncation at zero is concave in \(u\), being a minimum of affine bounds minus a maximum of affine bounds. Exact endpoint evaluations certify the claimed length.

In each finite set every point is the midpoint of two distinct members. A maximum of a proposed strict height gives a contradiction. The endpoint differences have nonzero doubled angular distance, so this also applies to the quantitative height above. The translates of the allowed phase interval by the distinct residues are disjoint. Integrating the requirement to delete at least one point from every copy shows that at least \(1/100\) angular measure per slice must be removed to support such a height. This gives a loss of at least \(J/100\) area if the reversal is used throughout the strip. [Lean finite maximum principle and residue checks](UpperAxisRigidity.lean) · [Exact phase widths](upper_axis_rigidity.py)

## Near-maximal total area forces the envelope

The restriction \(S_u\subset B_u\) in the stiffness estimate follows after a small deletion even when all upper angles are free. Let \(S\) have no upward primary midpoint and admit the preceding uniform angular stiffness inequality across ordinary primary midpoints on the block. Write \(D_L=|L\setminus S|\), \(E_L=|(S\cap\{s<1/2\})\setminus L|\) for changes in the original lower polygon. With \(A\) the original area, put \(\sigma=\big|A-|S|\big|+D_L+E_L\). Then for sufficiently small positive \(\sigma\),
\[
                         \lambda\ll V_H\sigma^{2/3}.
\]
The implied constant is absolute on fixing, for example, an interior interval of length \(J/2\). If the lower polygon is fixed and the total area equals \(A\), even a bounded weak midpoint-convex height with strict same-fibre inequalities almost everywhere in height is impossible (allowing finitely many exceptional endpoint differences on each such fibre).

To see the extra restriction, first discard at most \(2D_L\) upper measure outside the two nominal arcs with offsets \((0,k(u))\), where \(k(u)=b(R-u)\) for \(u<R\); at \(u>R\) discard the whole upper fibre. This uses the lower point taken twice, as in the earlier tail proof. On the nominal arcs denote the upper width at height \(u\) by \(h(u)\). Consider the tail interval
\[
 W=(356/1000,357/1000).
\]
It is contained strictly between the images of the two tail pairings \(u\mapsto u+1/4\) for \(0<u<J\) and \(u\mapsto u+1/5\) for \(V<u<G\). The proof of the area bound charges all gains to those images, with an integrated error of at most \(3D_L\) for missing lower partners. On \(W\) the old fibre fills both nominal arcs, so the unused loss satisfies
\[
 \int_W (2k(v)-h(v))\,dv \le A-|S|+4D_L+E_L.
\]
Indeed the actual lower area is \(|L|-D_L+E_L\); after the first deletion the remaining upper area plus that lower area is at least \(|S|-2D_L\). Adding the unused loss to the same area accounting gives the stated inequality. [Original tail pairing and lower-deletion accounting](UpperFibreOptimum.md)

For every \(0<u<G\) the same interval \(W\) detects any positive offset exceeding \(C\), or any negative-branch offset below \(g(u)\). Denote the overshoot of an occupied endpoint by \(z>0\). In either case \(z\le g(u)\), since \(k(u)-g(u)=bG<C\). For each \(v\in W\) take the lower partner at \(a=2v-1/2-u\), which lies strictly between zero and \(R\). Its original fibre has width \(w_a=1/2-b(R-a)\). In doubled tail-offset coordinates the forbidden interval runs from \(z-w_a\) to \(z\) and is clipped to \((0,2k(v))\), or reflected within that interval for a negative overshoot. The clipping gives the total forbidden measure across the two tail arcs,
\[
 \min\{z,w_a,2k(v),2k(v)+w_a-z\}\ \ge\ z/5.
\]
Here \(2k(v)+w_a-g(u)=1/2-C\), and each of \(w_a,2k(v),1/2-C\) exceeds \(bG/5\) throughout the rectangle. Missing lower partners of angular measure \(d_L(a)\) can restore at most \(d_L(a)\) across both arcs. Since \(da/dv=2\), integration costs at most \(D_L/2\). It follows that every such overshoot after the nominal-arc deletion satisfies
\[
 z/5000\le A-|S|+4D_L+E_L+D_L/2.
\]
Taking suprema yields the same bound for the edge excess on either arc. Exact comparisons at the corners of the rectangle certify the constants. [Spare-tail check](upper_axis_rigidity.py)

Restrict the remaining upper slices to positive offsets below \(C\) and negative offsets above \(g(u)_+\), with \(g(u)_+=b(G-u)_+\) here. This costs \(O(\sigma)\) integrated mass by the overshoot bound. Each resulting slice has width at most the old width. Below \(J\) this follows from reflection capacity. Between \(J\) and \(V\) it follows from the half-circle bound on measure. Between \(V\) and \(G\) the allowable width is at most \(2k-g\), and above \(G\) the old fibre already filled the nominal arcs. The integrated width deficit on any interior interval of \((0,J)\) is consequently \(O(\sigma)\), by summing the nonnegative deficits over the whole upper band. Restriction preserves the height inequalities. Applying the integrated stiffness estimate proves the result. At \(\sigma=0\) equality holds slice by slice almost everywhere, so the qualitative contradiction applies.
