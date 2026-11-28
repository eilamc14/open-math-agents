# A lower construction and a directional-cap example for Block44

Let \(U\) be the union of the 44 open Block44 cells in the \(11\)-grid on the two-torus. There are subsets of \(U\) of area arbitrarily close to
\[
\rho=\frac{17955813}{8555008}-\frac{1460421835}{1129261056}\sqrt2
=0.269927797950\ldots
\]
with a bounded height satisfying the midpoint inequality and strict for distinct endpoints. The [44-grid upper bound](Fiber44.md) uses the same strictness condition.

## A bounded-height construction

Translate the signed polygon from the [weighted-shell proof](WeightedTorusShell.md) by \((5/176,1/44)\) in its \((s,t)\) coordinates and intersect it with \(U\). The exact intersection area is \(\rho\). The checker clips the translated polygons and their integer translates to the Block44 cells over \(\mathbb Q(\sqrt2)\). The polygon and cell pieces have disjoint interiors, and their boundaries have area zero.

Use the translated **trimmed** polygon for the height, for which the intersection areas tend to \(\rho\) as the trim tends to zero. The signed block's base height \(F_0=Ks^2+(1+e)^2\) has nonnegative midpoint defect and controls the primary endpoint difference and the doubled angular difference. To check strictness, the only remaining distinct endpoints have the same primary coordinate and angular difference \(1/2\) modulo one. At a downward primary carry, the primary square has defect at least \(K/2\), which dominates the bounded angular loss. At an ordinary primary midpoint all three points have the same primary height. A trimmed lower fibre, or either upper angular lobe alone, has width less than \(1/2\). The endpoints must therefore lie in opposite upper lobes. Their midpoint has folded angular coordinate exactly \(1/2\) below the average folded coordinate of the endpoints, by the folded midpoint relation and the trimmed angular ordering. Since \((1+e)^2\) is strictly increasing and convex for \(-1/2\le e\le1/2\), its defect is strictly positive. Translation and restriction preserve these midpoint inequalities.

## Directional capacities alone

From the digit set remove
\[
(1,10),\ (3,0),\ (4,9),\ (5,2),\ (6,1),\ (7,3),\ (7,8).
\]
The remaining 37 digits meet each of the 132 affine lines in \(\mathbb F_{11}^2\) in at most five points. Let \(V\) be the union of their open cells. Along any primitive torus direction \(v\in\mathbb Z^2\), averaging over the circle parameter commutes with averaging over the 11 shifts by \(jv/11\). These shifts keep both fractional cell offsets fixed and run through an affine digit line, since \(v\) is nonzero modulo 11. At most five shifts are in \(V\). Consequently every such fibre has measure at most \(5/11<1/2\).

Yet \(|V|=37/121>(17-6\sqrt2)/28\), the area of the signed polygon. Thus the directional half-cap alone cannot give an upper bound below that area. This example only certifies the directional capacities.

Run the exact area and line checks from the repository root.

```sh
python3 research/erdos142/fiber44_lower.py
```
