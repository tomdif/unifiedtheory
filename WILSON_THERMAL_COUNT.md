# What the short-time Wilson trace resolves

Research draft · [Thermal estimate](WILSON_LARGE_VOLUME_THERMAL.md) · [Companion counting and correction formulas](../yang_mills_mass_gap/circle/PROGRAM.md#1104-counting-the-interacting-states-that-contribute-to-the-trace)

Assume the analytic inputs of the thermal estimate. Write $A_0=\pi^2/15$, $A_1=8\pi^4/315$, $V=N^3$, $N\ge 2R$, and use its notation. The operator is the homogeneous gauge-projected isotropic Wilson transfer in vacuum units, $P$. These are lattice energies.

## 1. Restrictions and counting

Use the fixed good-cut event $\mathcal A$ in [the reflected comparison, §2](WILSON_LARGE_VOLUME_GAP.md#2-good-cuts-and-slabs). The proof of (R6) before the trace-power limit gives the following direct statement on a periodic time circle of even length $m=b^{\gamma+o(1)}$ with $\gamma>0$. The probability of a bad initial cut is at most $b^{-10}$. Indeed the witnesses for this event are spatial rectangles on a single layer, and all periods exceed the $C\ell$ threshold in (R1). One does not need the time period to exceed the spatial rectangle lengths. Consequently for $H_{m,\mathcal A}=\operatorname{Tr}(\mathbf1_\mathcal A P^m)$,
$$
                 (1-b^{-10})H_m\le H_{m,\mathcal A}\le H_m .
$$
The same log asymptotic holds in the neutral scalar subspace with zero momentum, trivial electric center and all cubic symmetries. Let $B$ denote this projection. In [the companion identity (110.5)](../yang_mills_mass_gap/circle/PROGRAM.md#1103-the-pointwise-obstruction-in-the-neutral-scalar-sector), averaging the nonnegative twisted kernels and retaining the identity gives
$$
 \frac{H_{m,\mathcal A}}{384V}\le
     \operatorname{Tr}(\mathbf1_\mathcal A P^m B)\le H_{m,\mathcal A}.
$$
Only the upper bound uses operator order. A cut need not be invariant under the cubic symmetries for either step. The same holds without the cut. The log cost $O(\log V)$ is negligible even at the accuracy of §2. For the leading coefficient, monotonicity of the weighted trace sandwiches real times between adjacent even integers.

Write $E_i$ for the lattice energies $-\log q_i$ in either the full or the neutral scalar space. Let $w_i=1$ or the squared mass of a normalized eigenfunction on $\mathcal A$. The counting formula (110.7) now extends to each fixed $0<\gamma<1/4$ for this choice of cut,
$$
 \lim_{b\to\infty}\frac{m^3}{V}
    \log\sum_{E_i\le xV/m^4} w_i
       =4(A_0 x^3/27)^{1/4}\qquad(x>0).                           \tag{1}
$$
Indeed let $L=V/m^3$. For every fixed $\tau>0$ the log trace at time $\tau m$, divided by $L$, tends to $A_0/\tau^3$. Under weights proportional to $w_i e^{-\tau m E_i}$, the scaled log moment of $Y=mE_i/L$ at argument $t L$ tends to $A_0[(\tau-t)^{-3}-\tau^{-3}]$ for $|t|<\tau$. Markov bounds with small positive and negative $t$ give exponential concentration at $3A_0/\tau^4$. The upper counting bound minimizes $\tau x+A_0/\tau^3$. Undo the tilt on a small interval around $3A_0/\tau^4<x$ and increase the center to $x$ for the matching lower bound.

The counted window still reaches energies growing with volume. In particular one may change a fixed finite number of low levels without altering (1). For the same reason a lower bound on the kernel ratio $K(x,y)/\sqrt{K(x,x)K(y,y)}$ throughout $\mathcal A^2$ at this time cannot exceed $\exp[-(A_0-o(1))V/m^3]$. Test the putative bound against $\mathbf1_\mathcal A(x)\sqrt{K(x,x)}$ using $\|K\|\le1$. This applies even with $K=P^m B$.

## 2. The first lattice correction

For **even** $m=b^{\gamma+o(1)}$ with $0<\gamma<1/6$ we obtain
$$
 \frac{m^3}{V}\log H_m
      =A_0+\frac{A_1}{m^2}+o(m^{-2}).                            \tag{2}
$$
The same expansion holds for the restrictions above. The free coefficient $A_1$ is the one in (110.8) of the companion program, where the proven window was $\gamma<1/17$. To claim (2) we need more accuracy than is supplied by the leading limit.

We will show a stronger per-site estimate. For **even** $m=b^{\gamma+o(1)}$, $0<\gamma<1/4$, let $\omega$ be the Wilson quadratic dispersion. Then
$$
 \frac1V\log H_m =
    -6\int_{[-\pi,\pi]^3}\log(1-e^{-m\omega(p)})
                           \frac{d^3p}{(2\pi)^3}
             +\widetilde O(m/b).                                \tag{2a}
$$
The even-time qualification matters. Squeezing between neighboring even times only gives the leading limit in §1. Formula (2a) identifies the first correction when $m^6/b$ tends to zero with a polynomial margin.

### The rectangular upper chart with a larger aspect ratio

Shrink the spatial periods in [the pressure upper bound](WILSON_LARGE_VOLUME_THERMAL.md#3-upper-bound-on-a-small-periodic-torus) to the even integer $n=2\lceil (b/m)^{1/3}/2\rceil$ and keep time period $m$. Put $B_*=\sqrt{n/m}$, $W=n^3 m$. Then $m\le n\le N$, $W\asymp b$ and the four root restriction still costs $O(\ell)$ in log. We claim that the upper error in (4) there is now
$$
                         O(W\ell^C/b+\ell).                  \tag{3}
$$
Here are the checks where a polynomial aspect ratio matters.

* Simultaneously bisect the four intervals as before. In the comparison of two interpolated children along direction $i$ the initial extra path has length at most the parent side $h_i$. Moving it past the other coordinate segments involves only rectangles with one side in direction $i$. The change of weights pairs two parent corners differing in direction $i$, also requiring only interchanges of that parent segment with transverse segments. If the child step is $a_i$, the former error divided by $a_i$ is at most $C\ell\sum_{j\ne i}\sqrt{h_j/a_i}/\sqrt b$, and the latter has weight $a_i/h_i$ before division and is at most $C\ell\sum_{j\ne i}\sqrt{h_j/h_i}/\sqrt b$. Parent and child lengths in direction $i$ are comparable even after that side has reached one. The aspect ratio is $O(n/m)$ throughout. The scaled slopes therefore grow by at most $C\ell B_*$ per level. For sorting all paths to control the norms one can use the largest side on every axis, with total error $\widetilde O(n/\sqrt b)=o(1)$.
* The tube radius in scaled coordinates is now $\widetilde O(B_*)$. The gradient fixed point and the determinant expansion need $\ell^C nB_*/\sqrt b=o(1)$, which holds since $nB_*/\sqrt b=\sqrt{W/b}/m$. The scalar inverse diagonal is bounded uniformly by the three-dimensional inverse sum plus $O(m/n^3)$ for spatial zero.
* In the original sup tube, the log Jacobian and log Haar corrections are $\widetilde O(WB_*^2/b)$ by the skew trace argument. We will also need their field-dependent version
$$
  C\big(\|z\|_2^2+\sqrt W\|z\|_4^2\big)/b .
$$
This bounds their absolute size, with an inessential polylogarithm allowed. Indeed the squared Hilbert–Schmidt bound sums the squared individual column perturbations using the bounded inverse diagonal. The trace of the first-order part vanishes. The quadratic remainder has squared Hilbert–Schmidt norm at most $C\sum_e |z_e|^4/b^2$, giving the second term above by Cauchy–Schwarz. The small operator norm still follows from the sup tube.

### Fourth-norm control of the integral

Retain the four root constraints in the integral even after the gauge change, which conjugates each root holonomy. Write $z=l+Y$ with $l$ constant in spacetime and $Y$ the mean-zero transverse Gaussian. The free normalization has been factored out. The tube bounds $\|z\|_\infty$ and $|l|$ by $B=\ell^{C'} B_*$ for a fixed sufficiently large exponent. We give estimates on the part of the tube with $\|Y\|_4\le W^{1/4}T$, for $1\le T\le C_0 B$. The field-dependent volume estimate then costs $O(W(|l|^2+T^2)/b)$.

Write the scaled imaginary plaquette as
$$
           DY + b^{-1/2} C(l+Y,l+Y) + E(l+Y).
$$
The remainder after degree two satisfies
$$
 |E_p(l+Y)-E_p(l)|\le C b^{-1} (|l|^2 y_p+y_p^3),
             \qquad y_p=\sum_{e\subset p}|Y_e| .
$$
Indeed its local derivative is bounded by a constant times the squared local scaled radius divided by $b$. The constant terms $E(l)$ and $C(l,l)$ pair to zero with $DY$ by periodicity. In the lower bound $1-\operatorname{Re}U\ge|\operatorname{Im}U|^2/2$, discard the nonnegative square of the corrections to $DY$. The result is
$$
 \begin{split}
 S_{\rm Wilson}
    &\ge\tfrac12\|DY\|^2+F_l(Y)-C W T^2(|l|^2+T^2)/b,\\
 F_l(Y)&=b^{-1/2}\langle DY,C(l+Y,l+Y)-C(l,l)\rangle .
 \end{split}
$$
Use $|(DY)_p|\le C y_p$ and $\sum_p y_p^4\le C W T^4$.

For $j=1,2$ the Gaussian expectation of $e^{-jF_l(Y)}$ restricted to the same region is at most
$$
              \exp[C\ell^C W T^2 (|l|^2+T^2)/b].                \tag{4}
$$
To verify this, project each shell field and its curl separately by **Euclidean nearest point** onto closed fourth-norm balls of radii $W^{1/4}T\ell^{C''}$ and $r W^{1/4}T\ell^{C''}$ respectively, where $r$ is the shell radius. These projections leave the region unchanged by the absolute row sums of the periodic Fourier partial sums and their differences in [the shell proof, §2](WILSON_SHELL_ESTIMATE.md#2-frequency-shells-and-pointwise-bounds), now applied by convolution in fourth norm. They commute with each color sign change. The conditional increments therefore remain centered. The projections are nonexpanding in Euclidean distance by the variational inequality for convex projection, so the shell field and curl vary with Lipschitz costs $C/r$ and $C$. The accumulated lower fields and curls have fourth norms at most $\widetilde O(W^{1/4}T)$ and $\widetilde O(r W^{1/4}T)$. In differences of the trilinear expression use Hölder with exponents $4,4,2$, the last norm on the variation. Each term contains at most one factor of $l$ because $C(l,l)$ was subtracted. This gives conditional Lipschitz bound $\widetilde O(\sqrt{W/b}\,T(|l|+T))$, proving (4) by descending integration.

### Removing atypical fourth norms and constant modes

**Large fourth norm.** Its mean is bounded by $C W^{1/4}$ by the bounded coordinate variances. Its Lipschitz constant in unit Gaussian variables is at most $\widetilde O((n/m)^{1/4})$. Indeed on one shell $S_r$ of radius $r$,
$$
 \|v\|_4\le\sqrt{\|v\|_2\|v\|_\infty}
         \le C (|S_r|/W)^{1/4}\|v\|_2,\qquad
 |S_r|/W\le C r^3(r+1/m).
$$
The first bound uses the squared Fourier row norm on the shell, the second uses $r\ge c/n$. Composing with the covariance square root of norm $C/r$ and summing over shells gives the asserted bound.

Split $\|Y\|_4>W^{1/4}\ell$ into dyadic annuli with upper threshold $W^{1/4}T$ and lower threshold half that. Only $T\le C_0B$ occurs on the tube. The Gaussian rotation inequality bounds the free probability by $\exp[-c\sqrt W T^2/(B_* \ell^C)]$. Cauchy–Schwarz with (4) for $j=2$ and the Taylor and volume costs leaves the exponential tail, with a reduced constant. In fact
$$
     \frac{\sqrt W\,B_*^3}{b}=\frac{n^3}{m b}
                             =O(m^{-2}),
$$
so the probability exponent dominates $\widetilde O(WB_*^2 T^2/b)$ by a polynomial margin. The sum is negligible even after integrating the polynomial range of $l$.

**Large constant field.** On the remaining fourth-norm ball use $T=\ell$. Suppose $|l|>C_5\ell^2$. One of the four directions satisfies $|l_i|\ge |l|/2$. On its root line of length $n_i$, telescoping the actual product against the constant product and using the root constraint gives
$$
 {\rm dist}(\exp(n_i l_i/\sqrt b),1)
           \le b^{-1/2}(1+C\sum_{\rm line}|Y_e|).
$$
The exponential is locally Lipschitz for the group metric and multiplication preserves distance. Since $nB/\sqrt b=o(1)$ the left side equals $n_i|l_i|/\sqrt b$. Therefore the **average absolute value** of $Y$ on that line is at least $c|l|$ for large $b$.

This average has mean $O(1)$ and Gaussian Lipschitz constant at most $C\sqrt{\ell/n_i}$. To check the latter, restrict the covariance to the line and dominate the transverse projection by the identity on nonzero modes. The scalar covariance there is circulant with eigenvalues bounded by
$$
 \frac1{V_\perp}\sum_{p_\perp\ne0}\frac1{\Lambda(p_\perp)}
                          +C n_i^2/V_\perp ,
$$
where $V_\perp=W/n_i$. The last term comes from transverse zero and nonzero line frequency. It is bounded for either kind of line. The first term is bounded on the $n^3$ transverse cube. For transverse periods $n,n,m$, nonzero two-dimensional spatial frequencies cost $O(\log n)$ by the two-dimensional sum, and spatial zero costs $O(m/n^2)$. The map taking the average absolute value is $1/\sqrt{n_i}$-Lipschitz in the restricted Euclidean coordinates. This proves the variance-scale bound needed for concentration. Thus the required event costs at most $C\exp[-c m |l|^2/\ell]$ in free probability. Cauchy–Schwarz with (4) for $j=2$ absorbs the $\widetilde O(W |l|^2/b)$ log cost uniformly because $W=O(b)$ and $m$ grows polynomially.

**Small constant field.** For $|l|\le C_5\ell^2$ and $\|Y\|_4\le W^{1/4}\ell$, (4) and the volume estimates cost only $\widetilde O(W/b)$ in log. The 12 constant coordinates cost $O(\ell)$ in log. This proves (3).

Applying the upper bound on this smaller torus and the lower bound (6) of the thermal calculation on the original one, the errors per spatial site are $\widetilde O(m/b)$, including $O(\ell/n^3)$ and $O(\log(mV)/V)$. The vacuum subtraction costs $\widetilde O(m/b)$. The dispersion sum error from (8) is $O(m/n^4)=O(n^{-3})$ or smaller.

### Replacing the thermal sum

For $f_m(p)=-\log(1-e^{-m\omega(p)})$ the omitted-origin grid average at spatial size $n$ differs from its continuum momentum integral by $O(\log(2n)/n^3)$ for $2\le m\le n$. Cut out a ball about the origin smoothly between radii $1/n$ and $2/n$. No retained point is changed. The integral cost is $O(\log(2n)/n^3)$. The fourth derivatives of the cutoff function times $f_m$ have total $L^1$ norm $O(n\log(2n))$ by differentiating on annuli. Indeed derivatives of order $j\ge1$ of $f_m$ are bounded by $C_j |p|^{-j}$ since $x^j(d/dx)^j\log(1-e^{-x})$ is bounded on $(0,\infty)$ and $\omega$ has order-$j$ bounds $C_j|p|^{1-j}$. Four integrations by parts and Fourier aliasing give the claimed grid error. For this choice of $n$ the error is $\widetilde O(m/b)$ or smaller at both spatial periods. By (7) in the thermal argument this gives (2a). Multiplying the total per-site error by $m^5$ now gives $o(1)$ when $\gamma<1/6$.

Finally set $p=y/m$ and $r=|y|$. For $r\le m^{1/8}$,
$$
 m\omega(y/m)=r-\frac{r^3+\sum_i y_i^4/r}{24m^2}
                       +O(r^5/m^4).
$$
The first two derivatives of $-\log(1-e^{-x})$ are bounded by $C/x,C/x^2$ near zero and decay exponentially at infinity. Taylor integration is justified with an $O(m^{-4})$ remainder in the rescaled integral, and the omitted tail is exponentially small in $m^{1/8}$. The angular average of $\sum_i(y_i/r)^4$ is $3/5$. The second coefficient is therefore $(5\pi^2)^{-1}\int_0^\infty r^5/(e^r-1)\,dr=8\pi^4/315$. This proves (2) under the same analytic inputs. The [free dispersion diagnostics](scripts/wilson_large_volume.py) illustrate convergence on the free integral only. Using $p_i=\pi u_i^2$ on the positive octant, the 96-node rule per axis gives $m^2(A_m-A_0)\simeq2.47762$ at $m=64$ versus $A_1\simeq2.47388$, where $A_m$ denotes the rescaled free integral.
