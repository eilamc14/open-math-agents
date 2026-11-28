# Area of extensions of the EHPS polygon

Call a measurable set \(S\subset[0,1)^2\) admissible if some bounded measurable \(f:S\to\mathbb R\) satisfies
\[
 f(x)+f(z)-2f(y)\ge \lVert x-z\rVert_2^2
 \quad (x,z,y\in S,\ x+z\equiv 2y\pmod{\mathbb Z^2}).
\]
Say that \(S\) has no upward wrap if all such triples also satisfy \(y_1+y_2\le (x_1+x_2+z_1+z_2)/2\). This is the geometric condition used in EHPS Lemma 4.4 and is a separate hypothesis below. Write \(T_\varepsilon\) for the original three-piece EHPS region, and \(P_1,P_2,P_3\) for the closed polygons obtained by setting \(\varepsilon=0\) and taking closures. The closed limiting union \(P=\bigcup_iP_i\) has area \(7/24\).

**Claim.** Any admissible set with no upward wrap that contains all three limiting polygon interiors has area at most \(7/24\). More generally,
\[
\limsup_{\varepsilon\downarrow0}\ 
\sup\{ |S| : T_\varepsilon\subseteq S,\ S\text{ admissible and has no upward wrap}\}\le 7/24.
\]
The opposite limiting inequality follows by using \(S=T_\varepsilon\). This concerns the limiting area of extensions preserving the no-upward-wrap condition. At a single positive \(\varepsilon\), the claim permits improvements that vanish as \(\varepsilon\downarrow0\). Extensions allowing upward wraps are outside its scope.

### Geometric step

Let \(Q_i=\operatorname{int}P_i\), and \(W=\{(1,0),(0,1),(1,1)\}\). If \(S\) has no upward wrap and contains all \(Q_i\), it is disjoint from
\[
F=\bigcup_{w\in W,\,i,j}\left( (Q_i+Q_j+w)/2\ \cup\ (2Q_i-Q_j-w)\right).
\]
The first set consists of forbidden midpoints with two known endpoints. The second consists of forbidden endpoints with a known midpoint and another known endpoint. The vectors in \(W\) are all possible integer vectors \(2y-x-z\) with positive coordinate sum for unit-square representatives.

Exact rational polygon subtraction shows that, modulo finitely many line segments, the complement of \(P\cup F\) is the interior of the triangle
\[
R=\operatorname{conv}\{(1/6,1),(1/4,1),(1/3,5/6)\},\qquad |R|=1/144.
\]
For each of the 27 ordered candidates per kind, the checker takes the convex hull of the appropriate sums or differences of vertex pairs and subtracts that convex polygon from the current uncovered pieces. A difference from a convex polygon with counterclockwise edges decomposes into the part outside each edge and inside all preceding edges. These convex pieces are disjoint away from edges. Each cut intersects a line segment using the ratio of its signed linear forms at the endpoints. The computation asserts that the unique remaining positive-area piece has exactly the three stated vertices. Passing from closed polygons to interiors changes only polygon boundaries, since the interior of the sum of two full-dimensional convex sets is the sum of their interiors. The checker also verifies that adjoining the triangle interior gives no upward wrap among the polygon interiors. The geometric condition alone therefore allows a \(1/144\) gain. [Rational polygon checker](polygon_extensions.py)

### Height obstruction on the remaining triangle

Fix a point of the triangle interior and write it as \(x=(a,r-a)\). Then \(7/6<r<5/4\) and \(p<a<q\), where \(p=r-1\) and \(q=3/2-r=1/2-p\). The old right-hand slice contains
\[
 U_t=(1/2+t,r-1/2-t)\quad(p<t<1/2),
\]
and the old left-hand slice contains \(L_t=(t,r-t)\) for \(q<t<1/2\). Suppose \(S\) contains the old slices and \(x=L_a\). Whenever \(L_t,U_t\in S\), twice these points agree modulo \(\mathbb Z^2\) because they differ by \((1/2,-1/2)\). Taking both endpoints equal to \(U_t\) and midpoint \(L_t\) gives \(f(U_t)\ge f(L_t)\). Reversing their roles gives equality. In particular \(f(x)=g(a)\), where \(g(t)=f(U_t)\). Ordinary midpoint relations between right-hand points imply midpoint convexity of \(g\) on \((p,1/2)\). Boundedness of \(f\) implies that \(g\) is convex there by the bounded midpoint-convexity theorem. This uses boundedness on the slice directly.

Choose \(b\) such that \(p<b<\min(a,1/2-a)\) and \(c=b+1/4>q\). This is possible because \(a\in(p,q)\), \(q=1/2-p\), and \(p+1/4>q\) for \(r>7/6\). Also \(c<1/2\) because \(b<\min(a,1/2-a)\le1/4\). The points \(L_c,U_c\) are distinct endpoints whose ordinary midpoint is \(U_b\), and \(f(L_c)=f(U_c)=g(c)\). The EHPS inequality gives \(g(c)>g(b)\).

Set \(v=(a+b)/2+1/4\). We have \(v>c\), \(v<1/2\), and \(v>a\) since \(a-b<1/2\). Convexity and \(g(c)>g(b)\) imply \(g(v)>g(b)\) by expressing \(c\) as an interior convex combination of \(b,v\). By convexity again, \(b<a<v\) gives \(g(a)<g(v)\). But \(U_v\) is a torus midpoint of \(L_a,U_b\). Their ordinary midpoint is \(L_v\) and \(U_v-L_v=(1/2,-1/2)\). Therefore the midpoint inequality gives \(2g(v)\le g(a)+g(b)\), a contradiction. Lean checks the convexity contradiction and the parameter choices used here and below. [Real-variable lemmas](SliceHeight.lean)

### Positive gaps and limiting area

For \(\varepsilon>0\), let \(Q_i(\varepsilon)\) be the interiors of the three polygons used by EHPS. As \(\varepsilon\downarrow0\) they increase to \(Q_i\). Form \(F_\varepsilon\) from \(Q_i(\varepsilon)\) using the same sums and differences. The increasing union of \(F_\varepsilon\) is \(F\). Every candidate extension \(S\) is disjoint from \(F_\varepsilon\).

On the triangle the same height obstruction applies whenever \(r>7/6+\varepsilon\) and \(q+\varepsilon<p+1/4\). The right slice is unchanged and the old left slice contains \(L_t\) whenever \(q+\varepsilon<t<1/2\). In the proof above it suffices to choose \(c>q+\varepsilon\). Let \(R_\varepsilon\) be the portion of the triangle interior satisfying the two strict inequalities. These measurable sets increase to the entire triangle interior as \(\varepsilon\downarrow0\).

For each \(\varepsilon\), the area of every allowed extension is at most \(1-|(F_\varepsilon\cup R_\varepsilon)\cap[0,1)^2|\). By continuity from below the bound tends to \(1-|(F\cup\operatorname{int}R)\cap[0,1)^2|\), which is at most \(7/24\) by the exact polygon coverage. EHPS Lemma 4.4 and Proposition 2.2 supply the matching limiting lower bound from the original \(T_\varepsilon\). [EHPS, Section 4](https://arxiv.org/html/2406.12290v1#S4)
