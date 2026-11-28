# A 44-grid upper bound for Block44

Let \(U\subset(\mathbb R/\mathbb Z)^2\) be the union of the 44 open \(1/11\)-squares specified by `BLOCK44` in `Fiber22.py`. Suppose \(T\subseteq U\) is measurable and has a real height function \(h\) such that whenever \(x,z,y\in T\) and \(x+z=2y\),
\[
h(x)+h(z)\ge 2h(y),
\]
with strict inequality for distinct endpoints \(x,z\). Then
\[
|T|\le\frac{623}{1936}<\frac{39}{121},
\]
where \(|T|\) is normalized area.

Sample \(T\) on a common translate of the grid \((\mathbb Z/44)^2/44\). For a translation in \((0,1/44)^2\), the allowed indices are the 704 points obtained by subdividing each Block44 cell into \(4\times4\) cells. Grid midpoint equations are translation invariant. In each of the four parity cosets, write a grid index as \(2u+e\) with \(e\in\{0,1\}^2\). The midpoint constraint within a coset becomes the mod-22 constraint on \(u\). The 22-grid checker bounds each coset by 156 points. A 624-point sample therefore leaves exactly 20 unselected points in each coset.

The diagonal midpoint condition in both directions makes height constant within each occupied projection modulo 22. Order the occupied projections by decreasing height, breaking ties arbitrarily. For a projection \(g\) in this order, consider distinct endpoints in coset \(e\) with scaled indices \(u+v=g-e\pmod{22}\). When neither endpoint projects to an earlier projection, both heights are at most the center height. Strictness forces at least one endpoint to be unselected. Each order prefix thus gives a graph of pairs that the unselected points must cover in each coset. The same prefix specifies the beginning of the internal mod-11 order in every coset that contains any of its projections.

The checker enumerates order prefixes up to length seven. It prunes when a coset needs more than 20 unselected points to cover its graph, or when that graph and the initial internal order cannot be extended to a 21-projection prefix on the 22-grid. The latter test also uses the residual disjoint-line bounds of the 22-grid checker. In a residual line core, each center has at least the core minimum number of disjoint endpoint pairs. The highest retained projection must lose an endpoint in each such pair. If the whole core is omitted, it already accounts for at least that many unselected points. The residual cores in a partition are disjoint from each other and from the graph, so their bounds add. Reaching the call limit of an internal search leaves the outer prefix open. A 624-point sample has at least 156 occupied projections modulo 22, and each coset has at least 39 occupied projections modulo 11, so it would supply both required search prefixes. The checker excludes every length-seven possibility.

Averaging the grid count over translations in \((0,1/44)^2\) gives \(44^2|T|\), which proves the area bound.

Run both finite checks from the repository root with Python 3.10 or later.

```sh
python3 research/erdos142/fiber22_upper.py
python3 research/erdos142/fiber44_upper.py
```

The certificate uses exact integer arithmetic and finite exhaustive search in Python.
