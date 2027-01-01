# Keeping the plaquette variance scale when removing a closing shift

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Finite tests](scripts/wilson_marked_rectangles.py) · [Record](data/wilson_marked_rectangles.json) · [Two tori and transfer notation](WILSON_ORIENTATION_CURVATURE.md) · [Consequences at the prescribed coupling](WILSON_PRESCRIBED_BAND.md)

The auxiliary rectangular partition ratio $H$ in the orientation argument need not cost two powers of the bare coupling in a relative estimate. One can carry moments of a marked face through each change of periods. This works for the skew periods as well as the ordinary ones.

## 1. Finite estimate

Use §1 of [the orientation calculation](WILSON_ORIENTATION_CURVATURE.md#1-exact-setting) and set
$$
      d_b=\frac{1+(\log b)/n}{b},\qquad
      q=\sum_{\alpha,x}|w_\alpha(x)|^2 .
$$
Then its bounds (2) and (9) hold with **every $H$ on their right sides replaced by $H d_b^2$**, allowing an absolute change in the constants. In particular, for a one-tick row of distinct plaquettes,
$$
 \frac{\nu_G(E\le\theta)}{U(G)}
  \le C\left(\theta+\frac1{n-1}\right)
   \left[H(1+(\log b)/n)^2+b^2 f_n''(b)\,\frac{\sum_x |S(x)|^2}{q}\right]. \tag{1}
$$
Here $U(G)>0$. No pressure or continuum assumption enters this finite estimate. For $S=0$, $b\asymp\log n$ and bounded $H$, the relative bound at $\theta=O(1/n)$ is $O(1/n)$, independently of the scalar susceptibility.

## 2. Moment on a rectangular torus

Write $X=1-W_a$ for any one plaquette price. On any rectangular torus of volume $V=n^4$ and periods in $(n/4)\mathbb N$, for every fixed positive integer $k$,
$$
       \mathbb E X^k \le C_k d_b^k .                              \tag{2}
$$
Here is the argument from the [rectangular marked-cell estimate, appendix (5)–(6)](external/yang_mills/NeutralPlaquetteResponseInTheGaussianWilsonChannel.txt). Mark a unit four-cell containing the plaquette by $\exp[(b/8)\sum_{a\subset\mathrm{cell}}(1-W_a)]$. Read its integral in an ordinary axis. Within each one-tick strip the pattern on the two static boundaries is identical. The modified coefficients of crossing faces are nonnegative even after repeating marks in other axes, since a face is in at most four cells. The strip operator is positive. It has identical static multipliers on either side of the gauge-projected product of positive single-link kernels. Positivity of $e^{g x\cdot y}$ for $g\ge0$ on unit quaternions follows by expanding in tensor powers.

Schatten Hölder along a period of length $l$ bounds the trace of the product by the geometric mean of the traces in which each strip is repeated $l$ times. Iterate over the four axes. The terminal pattern is fully marked with log-average weight $1/V$ and empty otherwise. In particular
$$
  \log\mathbb E e^{bX/8}\le V^{-1}\log[Z(b/2)/Z(b)]
                            \le C(1+(\log b)/n).
$$
For the last bound, fix a spanning tree and restrict the remaining $3V+1$ links to angular caps of radius $b^{-1/2}$ to get $Z(b)\ge e^{-48V}(c b^{-3/2})^{3V+1}$. For $Z(b/2)$ retain only the crossing faces along one axis of length $l$, dropping their last layer. Given the links in that axis the open chains integrate with one factor at most $C b^{-3/2}$ for each of $3V(1-1/l)$ faces. These two counts give the claimed estimate since $l\ge n/4$. Integrate the tail $\min(1,\exp(C(1+(\log b)/n)-t/8))$ of $bX$ to obtain (2). The argument covers odd rectangular periods.

## 3. Transporting a moment across a shift

Write $I_\Lambda$ for unnormalized integration. Consider any of the period lattices in [the proof of (4)–(5)](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori), including the lattices after relaxing a diagonal. Each is in $(n/4)\mathbb Z^4$ and has determinant $n^4$. If $\Lambda'$ is obtained by removing the closing shift in one **ordinary** axis, then
$$
       |I_\Lambda(X^k)|^2\le Z_{\Lambda'} I_{\Lambda'}(X^{2k}).      \tag{3}
$$
Indeed enclose the mark in a block $A$ of width $w$ with bounded padding, and let $l$ be the height period. The integral is $\operatorname{Tr}(A K^{l-w}U)$ with the unitary closing translation $U$ commuting with the positive transfer $K$. Split $l-2w=a+c$ into two positive gaps. In a simultaneous eigenbasis, Cauchy–Schwarz on the diagonal, followed by adding the nonnegative off-diagonal terms, gives
$$
 |\operatorname{Tr}(A K^{l-w}U)|^2
 \le \operatorname{Tr}(K^l)\sum_i|A_{ii}|^2\lambda_i^{l-2w}
 \le Z_{\Lambda'}\operatorname{Tr}(A K^a A^* K^c).
$$
The final trace is an integral with the mark and its reflected copy on $\Lambda'$. Ordinary Cauchy–Schwarz there bounds it by $I_{\Lambda'}(X^{2k})$, since reflection in this axis only translates the real face type. The block can be padded symmetrically or asymmetrically. The location of either copy is immaterial.

Divide (3) by $(HZ_0)^2$ where $Z_0$ is the original cube partition. Each intermediate $Z_{\Lambda'}\le HZ_0$ by successive ordinary relaxations. Repeat (3) through all four axes, preserving periods already made rectangular. Now apply (2), with moment at most $16k$, and undo the square roots. Thus
$$
                  I_\Lambda(X^k)\le C_k H Z_0 d_b^k .              \tag{4}
$$
The ordinary centering constant of $X$ is at most $C d_b$ by (2) on the original cube. Therefore (4) with $k=2$ gives the same second moment bound for a centered face or a bounded sum of a bounded number of centered faces. A difference of two orientation averages has canceling constants and qualifies as well.

## 4. The two places moments enter

In [§2 of the orientation calculation](WILSON_ORIENTATION_CURVATURE.md#2-summable-differences-on-two-tori) use only the preceding marks. At bounded separation, ordinary Cauchy–Schwarz and (4) bound the two-mark integral divided by $Z_0$ by $C H d_b^2$. At large separation, the spectral comparison of each high difference leads to traces $\operatorname{Tr}(K^{a'}A K^{c'}A^*)$ on the relaxed torus. These too are ordinary two-mark integrals. For a diagonal reflection the second face can have a different orientation. Formula (4) applies to both, including when a face crossed a wall inside the padded block. Thus Cauchy–Schwarz gives the same improvement to the two factors in the spectral estimate.

Every subsequent estimate is homogeneous in this cost. This proves the substitution in the summable difference, the coincident row estimate, the orientation differences and the axial comparison with the $\pi/2$ mode. The scalar zero mode still costs $f_n''$. The odd row bound in (11) there has its own $U(G)$ term, which is unchanged. Divide by $U(G)\ge c b^{-2}q$ and absorb the resulting unit term in $H(1+(\log b)/n)^2$ to obtain (1).
