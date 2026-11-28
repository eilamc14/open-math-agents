# A sharp limit on angular curvature in three-term progression-free shells

The weighted shell construction on the signed torus polygon uses strong angular curvature on part of the polygon and weaker curvature on an upper strip. This note shows that the weaker scale on that strip is forced by its modular midpoints. It applies to every bounded measurable height satisfying the midpoint inequality, including joint heights that couple arbitrarily many polygon blocks. For the expected log determinant of the quadratic form that bounds endpoint differences, the existing construction attains the optimum up to an absolute multiplicative constant after exponentiation. The product theorem and its scope are given below. [Polygon, parameters, and integer lower bound](WeightedTorusShell.md)

Let $T_\varepsilon$ be the trimmed polygon from that construction. Normalize Haar area on the ambient two-torus to one. Let $F$ be bounded and measurable on $T_\varepsilon$, with $F(x)+F(z)\ge2F(y)$ whenever $x+z=2y$ there. Set $L_F=\inf_a\int_{T_\varepsilon}|F-a|$. Write $s=1/2+u$ on the upper strip $0<u<V$, and $T_{\varepsilon,u}$ for its angular fibre. For every compact interval $I\subset(0,V)$,
$$
\int_I\operatorname{osc}_{t\in T_{\varepsilon,u}}F(1/2+u,t)\,du
\le C_I\varepsilon^2 L_F .
$$
The constants here and below are uniform as $\varepsilon\downarrow0$. The quadratic order is attained on compact subintervals, after normalization, by the construction's base height $K s^2+(1+e)^2$ with $K$ a fixed sufficiently large multiple of $\varepsilon^{-2}$. Its angular oscillation stays bounded below there, and its centered integral is comparable to $K$.

A bound for a varying angular coefficient extends to the full strip. Suppose a measurable $\kappa(x)\ge0$ satisfies
$$
F(x)+F(z)-2F(y)\ge \kappa(x)\,\|2(t_x-t_z)\|_{\mathbb R/\mathbb Z}^2
$$
for same-fibre ordinary midpoints on either individual angular branch. Then, writing $D(u)=\min(u,V-u)$,
$$
\int_{T_\varepsilon,\ 0<u<V} D(u)^2\kappa(x)\,dx \le C\varepsilon^2 L_F. \tag{1}
$$
In particular $L_F=O(\varepsilon^{-2})$ implies a bounded integral of $(1+\kappa)^a$ on the strip for every $0<a<1/3$. This scale includes the weighted shell proof with $\varepsilon\asymp1/m$ and $m$ two-dimensional blocks. A polynomial increase in angular stiffness on a fixed positive proportion of the strip would contradict (1).

## The folded fibre

Use the parameters $b,R,G,V,J$ of the polygon, with $0<J<V<G$, and put $r(u)=b(1-R)u$, $g(u)=b(G-u)$, $a(u)=2r(u)-1/2$ and $\delta=2\varepsilon$. On the positive and negative angular branches respectively define
$$
w=2t-1/2-a(u),\qquad w=2t+1/2-a(u).
$$
The two trimmed intervals in $w$ are
$$
(\delta,W(u)-\delta),\qquad (2g(u)+\delta,L(u)-\delta),\qquad
L(u)=1/2+g(u),\quad W(u)=L(u)-b(J-u)_+ .
$$
These follow by substituting the arc endpoints and using $2bR-bV-bG=1/2$. Throughout $[0,V]$, $2g$ stays strictly between zero and $1/2$ and $W-1/2\ge b(G-V)>0$. The overlaps and interval widths therefore have positive uniform margins for small trims. If the trimming convention omits finitely many horizontal lines, omit their translates from the arguments below as well. They have zero measure in the integrations.

On each interval the bounded height is midpoint convex as a function of $w$, hence continuous and convex in its interior. The two branches agree on their overlap. Indeed two nearby endpoints $w-h,w+h$ on one branch have $w$ on the opposite branch as a modular midpoint, because the two angular representatives at $w$ differ by $1/2$. Let $h$ tend to zero and interchange the branches. Local convexity now gives a single convex function $\phi_u$ on $(\delta,L(u)-\delta)$. Write $M(u)=\sup\phi_u$. One-sided endpoint limits exist since the function is bounded and convex. These fibre suprema are measurable by taking rational relative positions in the fibre.

Take equal folded arguments $w+1/2$ on the two endpoint branches and $w$ on the positive centre branch, for $w$ just above $\delta$. These form a modular progression, so $\phi_u(w)\le\phi_u(w+1/2)$. On passing to the lower endpoint this shows the maximum is the upper trace $M(u)=\phi_u((L(u)-\delta)^-)$. Convexity also gives $\phi_u(2\delta)\le\phi_u(\delta+1/2)$.

## Sampling neighbouring heights

Set $\eta=4\delta/b$. For $u-\eta,u,u+\eta$ inside the occupied strip take a positive endpoint, a negative centre and a negative endpoint with folded arguments
$$
w_x=2\delta,\quad w_y=L(u)-\delta-\tau,\quad
w_z=2g(u)-4\delta-2\tau,\qquad 0<\tau<\delta/2 .
$$
They are all inside their respective branches. In particular the lower end of the negative branch at $u+\eta$ is $2g(u)-7\delta$. The identities $2w_y=w_x+w_z+1$ and $2a(u)=a(u-\eta)+a(u+\eta)$ give the torus midpoint relation in the original angles. The carry equations and the concave interpolation inequality used below have Lean proofs. [Folded carry lemmas](FoldedCarry.lean)

Letting $\tau\downarrow0$ yields
$$
2M(u)\le \phi_{u-\eta}(2\delta)+\phi_{u+\eta}(h),\qquad h=2g(u)-4\delta .
$$
At $u+\eta$, $h$ lies a fixed positive distance from both endpoints of the **union** of the two folded intervals. A nonnegative concave function on an interval takes at such a point at least a fixed fraction of its supremum, by interpolation toward the opposite endpoint. Apply this to $M-\phi$ at $u+\eta$. Writing $\Delta_\eta^2 M(u)=M(u-\eta)+M(u+\eta)-2M(u)$ gives
$$
\Delta_\eta^2 M(u)\ge c\operatorname{osc}\phi_{u+\eta}. \tag{2}
$$

There is also a direct discrete consequence if every torus progression has height defect at least $\lambda\|2(t_x-t_z)\|^2$. For these endpoint pairs the circular angular difference tends uniformly to $2g(u)+O(\delta)$, which stays bounded away from zero and one. Thus $\Delta_\eta^2 M(u)\ge c\lambda$ on an interior grid. Across $2n$ steps the endpoint midpoint deficit is at least $c\lambda n^2$. Taking $n$ proportional to $1/\varepsilon$ gives $\lambda\le C\varepsilon^2\operatorname{osc}F$. The discrete summation is checked in Lean. [Discrete curvature inequality](DiscreteCurvature.lean)

## Centering, integration, and the ends of the strip

Subtract any constant from $F$. On $2\eta<u<V-2\eta$, the preceding carry bounds $M(u)$ above by the average of two uniformly interior values in the neighbouring folded fibres, since $\phi_{u-\eta}(2\delta)\le\phi_{u-\eta}(\delta+1/2)$. Each interior value is bounded above by the mean over an interval of fixed radius by convexity. The integral of $|\phi|$ on a folded fibre is at most twice the angular integral of $|F|$, by the affine change of variables on each branch. A lower bound for $M(u)$ follows by averaging $\phi_u$ over its own fibre. Integration and minimization over the constant yield, writing $M$ for its centered version,
$$
\int_{2\eta}^{V-2\eta}|M(u)|\,du\le C L_F
$$
for a minimizing constant (a median).

For a compact interior interval choose a nonnegative twice differentiable cutoff equal to one on a neighbourhood of that interval. Integrating (2) against the cutoff moves the second difference to the cutoff by change of variables. Its second difference has size at most $\eta^2$ times its maximum second derivative. This proves the first oscillation estimate.

For a full-strip estimate use the cutoff $[(u-3\eta)_+(V-3\eta-u)_+]^2$. Its derivative is uniformly Lipschitz, so its second difference is $O(\eta^2)$, supported where the centered integral bound applies. At $u-\eta$ the cutoff is at least a fixed multiple of $D(u)^2$ when $D(u)\ge 8\eta$. On either branch any point can be paired with a point a fixed positive folded distance away and less than $1/2$ away, since both branches have uniformly positive width. Their ordinary midpoint lies on the branch, and the angular cost is bounded below. Hence $\kappa(x)\le C\operatorname{osc}\phi_u$ there. This proves (1) away from the two end intervals.

On the end intervals $D(u)^2=O(\eta^2)$. For each point on a branch integrate its same-branch inequality over the positive measure of partners at folded distances between $c_0$ and $2c_0$, taking a sufficiently small fixed $c_0$. The partner measure is bounded below uniformly even near a branch endpoint. Bound the height defect above by the sum of the three absolute centered heights with multiplicities $1,1,2$. The change of variable from partner to midpoint has Jacobian $1/2$. Integrating both endpoint coordinates gives $\int\kappa\le C\int |F|$ on these fibres with the chosen centering. This completes (1).

Finally apply Hölder to $(D^2\kappa)^aD^{-2a}$. The integral of $D^{-2a/(1-a)}$ in $u$ is finite exactly for $a<1/3$. This bounds the stated moment and hence the mean of $\log(1+\kappa)$. For independent uniform blocks, set the weight to one outside the strip. Markov's inequality applied to the product of the $a$-powers shows that a mean log weight of at least $t$ has probability at most $C_a^m e^{-amt}$. For $t$ a fixed positive multiple of $\log m$ this is $\exp(-\Omega(m\log m))$. This conclusion concerns pointwise midpoint inequalities and angular weights for this particular polygon. The numerical gap between the lower and upper bounds for $r_3(N)$ remains.

## The sharp product estimate

Give $T_\varepsilon$ its uniform probability measure and let $X=(X_1,\ldots,X_m)$ be independent uniform blocks. Write $\pi_\varepsilon$ for the probability that one block has $0<u<V$ in the upper band. A joint height $H$ is admissible if it is bounded and measurable and obeys the midpoint inequality for every modular progression in $T_\varepsilon^m$. Let $G(X)$ be a measurable positive semidefinite matrix of order $2m$, in the coordinates $(s_1,2t_1,\ldots,s_m,2t_m)$. Require the following coordinate tests.

* If only one physical coordinate varies and the three points in that block are an ordinary progression within one polygon cell, the joint height defect dominates the corresponding diagonal entry of $G(X)$ times the square of the circular endpoint distance in that coordinate. Here $X$ is the first endpoint.
* In particular the angular test holds on each individual angular branch of a fixed fibre.

Every pointwise quadratic bound on the full endpoint displacement with matrix $G$ implies these tests. They allow arbitrary off-diagonal entries subject to positive semidefiniteness. Zero determinants have logarithm $-\infty$. For nonconstant $H$ of positive variance, set $v=\operatorname{sd}(H(X))/\sqrt m$. Then, uniformly in $m\ge1$ and all sufficiently small $\varepsilon$,
$$
\sup_{H,G}\frac{\exp\{\mathbb E[\log\det G(X)]/(2m)\}}{v}
\asymp \varepsilon^{\pi_\varepsilon}
\asymp \varepsilon^{B/A},\qquad B/A=0.252681\ldots . \tag{3}
$$
Here $A$ is the polygon area and $B$ its exceptional-strip area before trimming. The trim changes their ratio by $O(\varepsilon)$. The lower bound holds even if the matrix is required to control the full endpoint displacement. Thus relaxing the matrix condition to coordinate tests in the upper bound preserves the order of the optimum.

**First projections.** For each $j$, average the joint height over the other $m-1$ coordinates, obtaining the centered function $f_j(x)=\mathbb E[H(X)-\mathbb EH(X)\mid X_j=x]$. Taking the defining product integral gives a representative satisfying the one-block midpoint inequalities. The same averaging of the two corresponding diagonal entries gives $U_j(x)$ and $V_j(x)$. The coordinate tests persist under integration because the other $m-1$ blocks can be held fixed across a progression. The centered first projections are mutually orthogonal in $L^2$ by independence. Expanding the squared norm of $H-\mathbb EH-\sum_j f_j(X_j)$ therefore gives $\sum_j\mathbb E f_j^2\le\operatorname{Var}(H)$. In particular
$$
m^{-1}\sum_j \mathbb E|f_j|\le v .
$$

**A bound in every cell.** Let $d(x)$ be the smaller of $1/8$ and the Euclidean distance to the boundary of the open polygon cell containing $x$. For the two pure coordinate directions $e_i$, use first endpoint $x$, last endpoint $x+h e_i$, and their ordinary midpoint with $|h|<d(x)$. In these small moves the circular coordinate distance is $|h|$ or $2|h|$. Integrating the test in $h$ gives a factor proportional to $d(x)^3$ on the coefficient. Integrate also in $x$. The absolute value of each of the three heights has integral at most a fixed constant times $\int |f_j|$, since for fixed $h$ the corresponding translation has Jacobian one. This proves
$$
\mathbb E[d^3(U_j+V_j)]\le C\mathbb E|f_j|.
$$
The areas of the $t$-neighbourhoods of all cell boundaries together are $O(t)$ for $t\le1/8$. Indeed the polygon has a fixed bound on both the number and the length of its straight sides, also after trimming. Consequently $\mathbb E|\log d|$ is bounded independently of $\varepsilon$. The integral of $|\log D|$ on the exceptional strip is bounded for the same reason in one variable. From (1), applied after averaging the joint height and coefficient, we have
$$
\mathbb E[\boldsymbol1_{\rm strip}D^2 V_j]\le C\varepsilon^2\mathbb E|f_j|.
$$

**Determinant.** Choose $j$ uniformly among the blocks and average over $X$. Hadamard's inequality bounds the determinant by the product of its diagonal entries. Conditional Jensen bounds the expected logarithm of a diagonal entry by the expected logarithm of its conditional mean $U_j$ or $V_j$ given its block. For $U_j$, divide by $v$, multiply by $d^3$, and use the bounded average of $d^3 U_j/v$ and the integrability of $|\log d|$. This gives $\mathbb E\log U_j\le\log v+O(1)$ for the random block index. For $V_j$ use the same argument off the strip. On the strip divide by $\varepsilon^2v$ and use $D^2$ in place of $d^3$. Equivalently, the piecewise normalized weight has bounded mean, so its expected logarithm is bounded above. After restoring the factors,
$$
\mathbb E\log V_j\le\log v+2\pi_\varepsilon\log\varepsilon+O(1).
$$
This proves the upper bound in (3). Upper bounds also follow by first working with the positive part of the log of the normalized weight, so zero entries cause no integration ambiguity.

**Attainment.** Use the sum of independent copies of the height from the weighted shell proof, with $K\asymp\varepsilon^{-2}$, and take the block diagonal matrix with entries $cK$ and $c(1+K a_0(s)^2)$ for sufficiently small fixed $c>0$. Here $a_0(s)$ is the distance to the closed exceptional primary interval, as in that proof. The existing pointwise endpoint inequality verifies this matrix, and $v=O(K)$. On the strip the angular entry is $c$. Off the strip the integral of $|\log a_0|$ stays bounded, since small positive $a_0$ confines the primary height to a pair of thin intervals. Thus the mean log determinant per block is at least $(2-\pi_\varepsilon)\log K-O(1)$. This proves the matching lower bound.

The determinant in (3) measures typical quadratic control under uniform product sampling. A proof that operates only on selected shells, uses another polygon, or exploits more information than this determinant may give a stronger bound for $r_3(N)$.

The carry identities, concave anchor estimate, and discrete curvature summation were checked against Lean 4.33.1 with Mathlib and warnings as errors. The integration, first-projection argument and determinant theorem above are written proofs.
