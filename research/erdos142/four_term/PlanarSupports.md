# Which planar supports could improve the four-term lower bound?

Let $S$ be a measurable subset of the unit torus $\mathbb T^d$. Suppose a scalar height $F$ on $S$ satisfies
$$
 F(a)+F(a+3d')-F(a+d')-F(a+2d')\ \ge\ c\|2d'\|^2
$$
whenever all four sites belong to $S$, for some $c>0$. The norm is distance to the integer lattice. In two dimensions, repeating such a support in the shell construction improves the leading constant for $r_4(N)$ if its area exceeds $25/81$. The known support of this area is $T^2$, with $T=(0,2/9)\cup(4/9,7/9)$. [Construction and prior work](../FourTermShell.md)

## A cyclic test that permits a different lift at each pair

Let $H=\{h:2h=0\}$ be the half-periods. Choose an element $t$ of finite order with $2t\ne0$. Write $x_i=x_0+it$. It is impossible to find half-periods $h_i$ along a whole cyclic orbit such that both $x_i+h_i$ and $x_{i+2}+h_i$ are in $S$ for every $i$.

Indeed let $D_i=F(x_{i+2}+h_i)-F(x_i+h_i)$. The two successive pairs interleave to form the ordered progression
$$
 x_i+h_i,\quad x_{i+1}+h_{i+1},\quad x_{i+2}+h_i,\quad x_{i+3}+h_{i+1}.
$$
Its step $t+h_{i+1}-h_i$ doubles to $2t$. Its height defect is $D_{i+1}-D_i>0$. Summing around the orbit gives zero. The same argument works if the orbit closes only modulo $H$, since the final offset can be chosen to identify the final pair with the initial one. [Lean cyclic obstruction](HalfPeriod.lean)

If $S$ is open, the enlarged set $U=S+H$ therefore contains no complete closed straight line of positive length in the torus. To prove this, parameterize such a line by $s\mapsto x_0+sv$ for a nonzero primitive integer vector $v$ and $s\in\mathbb R/\mathbb Z$. The preimages of the finitely many translates $S+h$ form an open cover of the parameter circle. Choose an integer $q>2$ large enough that every parameter arc of length $2/q$ fits inside a member of the cover, using its Lebesgue number. For $t=v/q$ each pair $x_i,x_{i+2}$ then admits a common half-period lift into $S$. Since $2t\ne0$, the cyclic test gives a contradiction. No continuity hypothesis on the height is needed.

## A sharp limit for a convex region in any dimension

Suppose a convex set $C\subset\mathbb R^d$ projects into $S$. Then its Euclidean volume is at most $2^{-d}$. In fact the interiors of its translates by $(1/2)\mathbb Z^d$ are disjoint. If two interiors overlapped, two interior points would differ by $v/2$ for some nonzero integer vector $v$. Their joining segment lies in the interior. Its translates by half-periods extend it to a complete closed straight line inside the open set formed by saturating the projected interior with $H$. Apply the preceding test to the projection of the interior alone. Disjointness now bounds the volume by the covolume $2^{-d}$, by integrating the sum of translated indicators over a fundamental cube. The open half-cube attains this bound with the ordinary squared Euclidean norm as height. Each coordinate increment of an arithmetic progression in the half-cube has a unique representative of magnitude less than $1/2$.

More generally the same packing argument applies to a convex region projecting into $S+H$ whenever $S$ is open. For the original convex-set statement one can also take the cost $c\|A d'\|^2$ for a nonsingular integer matrix $A$. In the fine-mesh proof choose $q$ so that $2Av/q$ is nonintegral. Every alternating step then has nonzero cost because doubling eliminates the half-period offsets. In the planar case the convex ceiling is $1/4$, below $25/81$.

## How much can be added while retaining the whole product?

For any measurable $S$ containing $T^2$ with the stated height property,
$$
 |S|\le \frac{25}{81}+\frac{8}{243}=\frac{83}{243}.
$$
The following certificate also locates all regions of positive area that remain candidates. Grid boundaries have area zero throughout. A translate of the grid of denominator $q$ with $9\mid q$, taken with offset in $(0,1/q)^2$, meets $T^2$ exactly at the product of the digit sets $[0,2q/9)\cup[4q/9,7q/9)$ in both coordinates. All references to cells below use this indexing.

On the nine-grid write $B=\{0,1,4,5,6\}$. If a new point has exactly one coordinate in $B$, a horizontal or vertical line through it has six occupied sites. This contradicts the one-dimensional nine-point obstruction. The other coordinates split into two classes $\{2,8\}$ and $\{3,7\}$, the orbits under the reflection $j\mapsto1-j\pmod9$ that preserves $B$. If both coordinates lie in the same class, one of the affine lines $j\mapsto(j,j)$ and $j\mapsto(j,1-j)$ contains five original sites and the new one. This again contradicts the obstruction. Translation by the grid offset preserves the argument. [Lean nine-point obstruction](NineGrid.lean)

Reflect either torus coordinate about $1/9$, or swap them, to bring each surviving cell into the rectangle $(2/9,1/3)\times(1/3,4/9)$. These maps preserve $T^2$. There are eight such rectangles before normalization. On the 27-grid the normalized rectangle consists of $x\in\{6,7,8\}$ and $y\in\{9,10,11\}$. Every cell with $y=9$ or $10$ has an exact inconsistency certificate. For example, for the proposed new site $(7,10)$ the following five walks lie on the line $x+y=17$ modulo 27. Their first-coordinate sequences are
$$
 (0,14,1,15),\ (1,3,5,7),\ (2,7,12,17),\ (3,15,0,12),\ (5,17,2,14).
$$
All their sites belong to the original product or are the proposed new site. Each step has nonzero double. In the sum of the five defects every height cancels. The other five certificates use the same cancellation with positive integer multiplicities. The checker verifies the support, steps, weights and every integer coefficient directly from the listed walks. This leaves only $3/27^2$ area per normalized rectangle, giving the bound. The argument also works if $S$ contains almost all of $T^2$, since almost every translated finite grid avoids the exceptional null set. [Exact walks](planar_grid_27.json) · [Independent integer verifier](check_planar.py)

The coarse grid alone leaves room for improvement. On $(\mathbb Z/9)^2$ the product $B^2$ together with $(2,3),(2,7),(7,8)$ admits an integer height with strictly positive defect on all 80 directed nonconstant four-term progressions among its 28 sites. The same verifier checks every start and step. Whether any region of positive area can be added to the continuous product remains open.

Run the verifier with the project-local Python from the workspace root.

```sh
.venv/bin/python research/erdos142/four_term/check_planar.py
```
