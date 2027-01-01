# The optimal Euclidean price for a four-party matching conversion

Four parties \(A,B,C,D\) can share two dimension-\(q\) Bell pairs in three matchings. Write \(H=AB\otimes CD,\ V=AD\otimes BC,\ D_{\rm pair}=AC\otimes BD\). Use the coherent direct sum \(H\oplus V\) as input, with the same branch label locally distinguishable at every party. The output is \(D_{\rm pair}\). Rates below count output copies per input in asymptotic tensor restriction over \(\mathbb C\).

At \(q=8\), every compatible-cut quantum functional in the test passes the rate-one comparison, but the Euclidean spectral point gives rate at most \(4/(3\sqrt2)=0.94280904\). Optimizing the placement of the parties over every real Hilbert space gives exactly this same upper bound. The actual conversion rate remains between \(2/3\) and \(4/(3\sqrt2)\) using the explicit routing protocol and this price. [OpenAI, Euclidean prices, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) · [Tensor, cut and protocol checks](scripts/tensor_euclidean_entanglement_conversion.py)

## Price of any placement

Let \(h=|AB|+|CD|,\ v=|AD|+|BC|,\ d=|AC|+|BD|>0\), with \(W\) the normalized mean width of the four-point hull. A single \(q\)-wire of length \(\ell\) has spectral value \(q^{\ell/W}\). Multiplicativity on the two payload wires and additivity on the flagged source give the upper bound
\[
 R\le U_q=\frac{W}{d\log q}\log\big(q^{h/W}+q^{v/W}\big).
\]
Any placement has affine dimension at most three. This formula uses only the paper's evaluations on wires and the defining spectral-point axioms. Its geometric optimization does not require the spectral point to be unique on arbitrary tensors.

On the unit square the width is half the perimeter, \(W=2\), and the input and output spectral values are \(2q\) and \(q^{\sqrt2}\). At \(q=6\) these are \(12\) and \(12.6029453\), already a strict obstruction. Across any singleton cut each matching crosses one wire. A compatible four-party family contains at most one balanced cut. For that cut at least one side matching crosses at least as many wires as the target. The same matching therefore suffices on the entire family for every choice of cut weights. The checker also verifies all seven ordinary flattening ranks directly. This comparison covers the stated compatible-cut spectral points. Crossing-cut entropic tests can behave differently. [Cut-family and crossing-cut calculations](scripts/tensor_euclidean_entanglement_conversion.py)

The shared branch flag is consequential. If both input and output are *products* of Bell pairs or shared GHZ labels of arbitrary dimensions on arbitrary subsets of parties, passing every individual flattening-rank bound already implies passing every Euclidean-price bound. To see this, project the parties onto a random line, then integrate over the thresholds between the smallest and largest projections. A GHZ factor on a subset contributes \(\log q\) to its cut log-rank precisely when the threshold splits that subset. Integrating gives its projected range times \(\log q\), and averaging directions gives its normalized mean width times \(\log q\). Summing over factors recovers the Euclidean price. The same positive weights on individual cut log-ranks apply to both products. On the square the normalized threshold distribution gives weight \((1-1/\sqrt2)/2\) to each singleton, \((\sqrt2-1)/2\) to each of the two straight side-separating balanced cuts, and zero to the crossing diagonal partition. The direct sum is where the spectral point's additivity makes possible a separation from all these individual tests. [Euclidean prices, §1.1 and Theorem 5.3](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)

## Reducing all placements to rectangles

Write the endpoints of the two diagonal pairs as \(t/2\pm u\) and \(-t/2\pm w\). Moving their midpoints together sets \(t=0\) and fixes \(d=2(|u|+|w|)\). Each side sum has the form \(|t+y|+|t-y|\), with \(y=u-w\) or \(u+w\), and is convex and even in \(t\). The projected range of the four points is also convex in \(t\) and even under \(t\mapsto-t\), since the point set is then its negative. Averaging ranges over directions shows \(W(0)\le W(t)\), including across dimension changes using the same ambient projection measure.

The numerator \(W\log(e^{hL/W}+e^{vL/W})\), \(L=\log q\), increases in both side sums. Its derivative in \(W\) is the binary entropy in natural units of the two normalized exponential weights, which is positive. Thus centering can only improve the bound.

The centered hull is a planar parallelogram with \(W=(h+v)/2\), including the segment by continuity. The parallelogram law gives \(h^2+v^2=8(|u|^2+|w|^2)\ge d^2\), with equality at \(|u|=|w|\). Rectangles realize equality for every side-length ratio. Therefore the infimum over all placements is exactly the minimum over \(0\le x\le1\) of
\[
 F_L(x)=\frac{L+\log(2\cosh(Lx))}{L\sqrt{2(1+x^2)}},
 \qquad x=\frac{|h-v|}{h+v}.
\]
The endpoint \(x=0\) is a square. The other endpoint is a segment with coincident adjacent parties and is approached by thin rectangles if all sites must be distinct.

## The endpoint theorem

For every integer \(q\ge2\),
\[
 \inf U_q=\min\left\{\frac{\log(2q)}{\sqrt2\log q},
                       \frac{\log(1+q^2)}{2\log q}\right\}.
\]
For \(q\ge4\) put \(z=\sqrt{1+x^2}\). The derivative of \(\log\cosh(Lx)\) with respect to \(z\) is \(L\tanh(Lx)\sqrt{1+x^2}/x\). It decreases on \(0<x\le1\), because \(\sinh(2Lx)>2Lx(1+x^2)\) when \(L\ge\sqrt{3/2}\), by the cubic term in the hyperbolic sine series. Hence the numerator of \(F_L\) is concave in \(z\). Its value between the endpoints is above the line joining its endpoint values. Dividing that line by a positive multiple of \(z\) proves the smaller endpoint ratio is the minimum.

For \(q=2,3\), the sign of \(F_L'(x)\) at \(x>0\) is the sign of
\[
 L(1/x+x)\tanh(Lx)-L-\log2-\log\cosh(Lx).
\]
Concavity of \(\tanh\) on the positive half-line implies \(\log\cosh y\ge y\tanh(y)/2\). For \(x\le1/\sqrt2\) this bounds the expression by \(5L^2/4-L-\log2<0\). For \(x\ge1/\sqrt2\), use \(\tanh L\le4/5\) and the maximum of \(1/x+x/2\) at the left endpoint to bound it by \((\sqrt2-1)L-\log2<0\). This proves the endpoint formula also for the two smaller dimensions.

The second endpoint always exceeds one. The first drops below one precisely when \(q^{\sqrt2-1}>2\), first at integer \(q=6\). Whenever it drops below one the square is the unique optimizing shape up to similarity. Strict concavity excludes interior side ratios, equality in the diagonal estimate requires equal half-diagonal lengths, and equality of both centered side sums with the original values forces \(t=0\) when the half-diagonals are independent. The numerical check independently integrates projected ranges for skew placements and compares with the analytical reduction. This establishes optimality within the paper's Euclidean-price family for this pair of tensors. Other monotones and conversion protocols can still tighten the rate interval. [Executable verification](scripts/tensor_euclidean_entanglement_conversion.py)
