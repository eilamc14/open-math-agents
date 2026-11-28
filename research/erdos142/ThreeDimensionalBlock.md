# A coupled three-dimensional torus block for the Roth construction

Write $A_*=(17-6\sqrt2)/28$. Adding an independent half-interval to the signed planar block gives volume $A_*/2=0.152048546888597\ldots$. We construct three-dimensional blocks with limiting volume $\rho_2=0.15273002902515853\ldots$. Exact calculation also gives a ceiling of $0.1532821149719197\ldots$ for all changes confined to the upper angular section with our final lower section and layer heights fixed. The new dimension uses the region left uncovered by a planar sumset. To improve the leading integer bound of the signed planar construction, a three-dimensional block would need volume above $A_*^{3/2}=0.167694339958338\ldots$. The construction gives a gain within three dimensions. The sharper integer lower bound still comes from the planar block. [Planar construction](https://github.com/Deldor14/open-math-agents/tree/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell) · [Planar shell bound](WeightedTorusShell.md)

## A construction by clipping the planar block

Write $P$ for the signed planar polygon in the coordinates $(s,t)$ of the [weighted-shell proof](WeightedTorusShell.md). Take $A=P\cap\{s<2/3\}$ on the two-dimensional torus. Let $J$ be the open square of side $1/2$ with lower left corner $(1/3,-23/98+16\sqrt2/49)$. On the torus put
$$
C=J\setminus(\overline A+\overline A),\qquad
B=[2]^{-1}C .
$$
Here $[2]$ is multiplication by two on both angular coordinates. The outer coordinate is denoted by $z$. Use $A$ above $0<z<1/2$, and $B$ above $1/2<z<3/4$.

An upward primary midpoint would have $z_y=(1+z_x+z_w)/2<3/4$, implying $z_x+z_w<1/2$. Both endpoints must lie in the lower layer and the centre in the upper. Their angular coordinates would give a point of both $A+A$ and $C$, which are disjoint. The other possible primary midpoints are ordinary and downward.

The exact calculation uses the polygon specified by CubeJerry and Deldor14, including the factor $1/2$ in its upper-arc parameter $v$. Clipping yields
$$
|A|=4/7-53\sqrt2/224,qquad
|C|=19/98-193\sqrt2/4704 .
$$
Since $|B|=|C|$, the volume is $|A|/2+|C|/4=\rho_0=131/392-2419\sqrt2/18816=0.152371247481903\ldots$. The checker clips each of the original polygon cells, forms the convex hull of the pairwise vertex sums, translates the resulting polygons into the unit tile, and subtracts them from $J$ without double counting overlaps. Every intersection and area uses exact arithmetic in $\mathbb Q(\sqrt2)$. [Construction checker](three_dim/verify_construction.py) · [Polygon and arithmetic routines](three_dim/verify_sumset.py)

## A joint choice of the angular sections

We can gain more by varying the lower angular polygon $A$ and the upper doubled section $C$ together. The outer layers and their heights in $z$ stay as above. In $A$, each lower primary cell has one interval in $t$ and each upper primary cell has two signed intervals. All endpoints are affine in $s$ on each cell. The three lower primary cells extend from $0$ to $1/2$, with an interior jump at $12/25$. The three upper primary cells extend from $1/2$ to $2/3$. Four trapezoids form $C$ inside one translated half-square. The tables of endpoints specify the two polygons completely. [Exact profile and checker](three_dim/verify_joint.py)

The checker verifies the signed planar carry inequalities at every vertex of each feasible polygon of endpoint heights. Each inequality is affine there, after expanding each maximum into its two alternatives. It then forms every pairwise sum of closed cells of $A$ in the original signed angular coordinates. If $(x,y)$ is a lifted sum, the four translations $(x-i,y+j)$ with $i,j\in\{0,1\}$ exhaust possible intersections with $C$ in the unit tile. Each clipped intersection has zero area. Since the sets we use are open, this excludes an intersection of $A+A$ with $C$. Exact polygon areas give $|A|=0.231371816595848\ldots$ and $|C|=0.147377263487805\ldots$, with $|A|/2+|C|/4=\rho_1=1007287571963/5600000000000-(108271/5600000)\sqrt2=0.15253022416987547\ldots$.

To construct the angular height on this modified $A$, trim a strip of width $\varepsilon$ at every primary knot, including $12/25$, and trim both ends of each retained angular interval. This loses $O(\varepsilon)$ area. For an ordinary primary midpoint with sufficiently close endpoint heights, all three points lie in the same primary cell. On a lower cell the angular midpoint is ordinary: transport the trimmed endpoints to the middle fibre using the bounded slopes, then use its width less than $1/2$. Use $t^2$ there. On upper cells write $e=2(t-c)$ where $c=1/4$ or $-1/4$ is the signed arc centre. All lifts are in $(-1/2,1/2)$. For same-sign endpoints $e_y-(e_x+e_w)/2$ is an integer and equals zero. For opposite signs it is a half-integer. At equal heights the table inequality $P+U+2\max(V,M)<2$ rules out $-1/2$: the maximum endpoint average is $(P+U)/4$ and the centre exceeds $-\max(V,M)/2$. The strict margins persist for close heights by continuity on each of the finitely many closed cells. Hence $e_y\ge(e_x+e_w)/2$, and the decreasing quadratic $(e-2)^2$ supplies a gap at least $(e_x-e_w)^2/2$. Differences of $e$ represent doubled angular differences modulo one. A sufficiently large multiple of $s^2$ pays any bounded angular loss for separated primary endpoints or a downward primary midpoint. The verified lower/lower and lower/upper inequalities rule out upward primary midpoints.

## Filling gaps in the lower angular polygon

Retain the outer intervals $(0,1/2)$ and $(1/2,3/4)$. Enlarge the lower angular section by adding two wedges in the lower primary band of $A$. On each selected cell let $l(s)$ and $h(s)$ be the old lower and upper endpoints. On the cell $(R,12/25)$ add points with $h(s)-1/2<t<l(s)$. On $(12/25,1/2)$ add points with $h(s)<t<l(s)+1/2$. In both wedges first remove the closed set $\overline C-\overline A$ on the torus. The retained pieces have total area $0.0003945660062685\ldots$. Denote the enlarged section by $Q$.

Every added point has $5/12<s<1/2$. It cannot be an upward angular-primary centre, and an upward primary centre at height at most $2/3$ would require endpoint heights summing to at most $1/3$. Thus the new points create no such progression. For an ordinary midpoint on either enlarged primary cell the lower angular coordinates lie within one affine strip of width $1/2$. The average of the angular endpoints is in that strip at the middle height. The centre differs from it by a multiple of $1/2$, so the two agree. After trimming the seams the same angular height proof applies to $Q$. The removal of $\overline C-\overline A$ excludes new mixed sums in $C$. Two added points have primary sum strictly between $5/6$ and $1$, beyond the primary range of $C$.

Finally, take the open half-square $J$ with lower left corner $(1/3,57069/10^6)$, and replace the upper doubled section by $J\setminus(\overline Q+\overline Q)$. The new upper angular area is $0.1473873508964007\ldots$. Exact clipping gives $|Q|/2+|J\setminus(\overline Q+\overline Q)|/4=\rho_2$. Repeating the clipping on the entire torus leaves only $0.14959569468344536\ldots$ uncovered. For any choice of upper doubled section compatible with $Q$, the volume is therefore at most $0.1532821149719197\ldots$. This rules out improving the integer bound by changing that section alone. [Exact extension, area and ceiling checker](three_dim/verify_extension.py)

## Why the block gives a progression-free shell

For any fixed small $\varepsilon>0$, trim $A$ at the primary knots and angular arc endpoints of the chosen profile and omit the outer strip $|z-1/2|\le\varepsilon$. The planar energy on the lower layer is bounded and its midpoint difference controls the squared torus distance between the doubled angular endpoints in each coordinate, up to a positive constant. This follows from the primary and doubled-secondary inequalities of the signed polygon. On the upper layer use the squared Euclidean norm of the unique lift of the doubled angular point in $J$. In a progression its doubled centre is the ordinary Euclidean midpoint of its doubled endpoints: all three lie in the same open half-square. Its midpoint difference therefore gives half the squared distance between the two lifted endpoints.

Add $Kz^2$ to these piecewise angular heights. At an ordinary primary midpoint with endpoints in the same layer, the centre is in that layer too. For mixed endpoints the gap between their heights is at least $2\varepsilon$, so a sufficiently large $K$, depending on $\varepsilon$ and the bounds on the angular heights, pays any bounded angular loss and supplies positive quadratic separation. At a downward primary midpoint the quadratic has a uniform positive extra gap, since $(z_x+z_w)/2=z_y+1/2$. In all cases the full height gap dominates a fixed positive multiple of the squared endpoint torus distance after the map $(z,s,t)\mapsto(z,2s,2t)$.

The map preserves Haar measure, including after composition with multiplication by any positive integer. For clarity, tensor $m$ trimmed blocks of volume $\rho$ and use a shell of width $w$. A positive fraction of product mass lies in a total-height band of length $O(\sqrt m)$, by the variance bound. Some shell has mass $\gg\rho^m w/\sqrt m$ for $w\le\sqrt m$. Images of endpoint differences for progressions in the shell belong to a torus ball of radius $O(\sqrt w)$, of measure at most $(Cw/m)^{3m/2}$. Choose $w=c m N^{-2/(3m)}$ and a torus direction for which no positive multiple below $N$ hits that ball after the doubling map. A random translate then selects at least its expected number of indices in $[1,N]$, and those indices contain no nonconstant three-term progression. Optimizing $m$ and then letting the trimming tend to zero gives the leading coefficient $2\sqrt{(2/3)\log(1/\rho_2)}=2.23850154\ldots$ as an arbitrarily close upper threshold for this construction's exponent. Constants in the shell estimate can depend on the fixed trimming. [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290)

## Why the full planar polygon cannot simply be kept below

For the untruncated signed polygon the torus convolution $1_P*1_P$ is positive everywhere except on two closed segments. In the notation $b,R,r$ of the planar construction they are
$$
R\le s\le 2R,\qquad t=r(s)\quad\hbox{or}\quad t=2bR-bRs .
$$
Thus if the lower half uses the full $P$ at every outer height, no positive-volume upper section is possible under the upward-exclusion rule. Indeed take two lower endpoints of the same outer height $z-1/2$ for any proposed upper height $z$. Every doubled angular point outside those two segments is their possible sum. Preimages of the segments under doubling have zero area.

The sumset checker verifies that the interiors of 149 translated sum polygons cover the entire tile away from the asserted segments. It first proves the uncovered area is zero, then checks all 387 candidate boundary segments, including their endpoints. For open polygons the convolution is positive exactly when the two translated open sets intersect. Removing finitely many knot lines leaves convolution unchanged pointwise. [Sumset checker](three_dim/verify_sumset.py)

## An obstruction for product angular sections

Suppose more generally that a torus block has one ordered primary coordinate and $m\ge1$ angular coordinates. Assume each horizontal fibre is a Cartesian product in fixed angular coordinates, each factor has Haar measure at most $1/2$, and upward primary midpoints are excluded. The measure of the block is at most
$$
\frac{1}{3\,2^{m-1}}.
$$
The cap on each nonempty factor follows, for example, from a bounded angular midpoint height with uniformly positive cost away from a finite subgroup along that coordinate, by fixing points in the other factors and applying the circle argument in the [area-ceiling proof](TorusWidthCeilings.md).

Use primary heights $u,u+1/3,u+2/3$ with the last as midpoint. Write $X_i,Z_i,Y_i$ for the factor sets in coordinate $i$. At least one coordinate has $(X_i+Z_i)\cap[2]Y_i=\varnothing$, since otherwise independent choices in every coordinate assemble an upward midpoint. If the three product measures are positive, the torus sum inequality and the measure of the doubling preimage give $|X_i|+|Z_i|+|Y_i|\le1$ in that coordinate. All other factors have measure at most $1/2$. The sum of the three product measures is at most $2^{1-m}$. The same inequality holds if one row has zero measure. Integrate over $0<u<1/3$. For three-dimensional blocks this ceiling is $1/6$, already below $A_*^{3/2}$. For $m\ge2$ the ceiling per coordinate decreases with $m$. Coupled angular sections escape this particular argument. The product inequality and the strict algebraic comparison are checked in Lean. [AngularProduct.lean](AngularProduct.lean) · [Macbeath's torus sum theorem](https://doi.org/10.1017/S0305004100028012)
