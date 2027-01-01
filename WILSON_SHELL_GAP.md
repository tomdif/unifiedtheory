# A weak-coupling comparison up to a logarithmic loss from the rectangle cutoff

Research draft · [Overview](WILSON_MASS_GAP_PROGRESS.md) · [Earlier estimates](WILSON_PERIODIC_SLAB.md) · [Finite tests](scripts/wilson_growing_box_gap.py)

The [large-volume comparison](WILSON_LARGE_VOLUME_GAP.md) uses the shell calculation on smaller reflected blocks and removes the upper size cutoff at the cost of a volume-dependent bound.

## 1. Proposed bound

Use the ordinary four-dimensional isotropic SU(2) Wilson transfer on an even spatial cube of side $N$ with all electric sectors included. Write $q=\lambda_1/\lambda_0$ and $\ell=\log(2+b)$ as in [the two-time comparison](WILSON_GROWING_BOX_GAP.md). Subject to the analytic inputs there, in particular the companion [rectangle estimate (R1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md), the following argument gives
$$
 \boxed{-\log(1-q)\ \le C N\sqrt b\,\ell^{C_1},
       \qquad b^{1/6}\le N\le\sqrt b/\ell^{D_*}.}                 \tag{A}
$$
Here $C,C_1$ and $D_*$ are fixed and $D_*$ may be taken larger than $C_1+10$. This is a proposed asymptotic estimate with no numerical value for the constants. It uses the periodic rectangle and linear identities from the earlier comparison. It does not need its open-box upper estimate. All analytic arguments still require mathematical review.

Take $m=N$ short ticks, $k=4\lceil\sqrt b/4\rceil$ long ticks, $V=N^3$ and $W=(m+1)V$. The desired log allowance is $\widetilde O(N\sqrt b)$, where tildes allow fixed powers of $\ell$. In the short upper bound we will need only $\widetilde O(N^2)$. These choices would make the earlier absolute bound $mV/\sqrt b$ too expensive. Three changes allow the longer short slab.

* A [divergence weight on each gauge orbit](WILSON_DIVERGENCE_GAUGE.md) gives independent scalar Gaussians in the interior. The endpoint gauge integrals remain in the argument.
* [Integration by frequency ranges](WILSON_SHELL_ESTIMATE.md) uses the derivative in the cubic interaction. On each range the derivative compensates for the size of the Gaussian covariance square root. Independence of the colors cancels the first moment.
* [The vacuum estimate with the same cancellation](WILSON_SHELL_PRESSURE.md) limits the cost of comparing $k$ with $m$ ticks to $\widetilde O(kV/N^2)$.

The powers of $\ell$ in the estimates are fixed before choosing $D_*$. We can take it large enough for any finite list of restrictions $N\ell^C/\sqrt b=o(1)$ below. The tick count $k$ can exceed the marked rectangle cutoff. No marks are imposed on the interior of the long path.

## 2. The upper bound at fixed endpoints

Take the good cuts $\mathcal A$, canonical endpoint residual $u$, function $f$, product $\mathcal B_j$ and normalized transfer $P$ of [§2 of the two-time argument](WILSON_GROWING_BOX_GAP.md#2-the-two-time-scales). In particular $f(x)=\mathbf1_{\mathcal A}(x)e^{-(u,L_m u)/2}$. For the good part $G$ of $P^m$, mark the entire periodic spatial slab of length $m=N$ as in [the periodic slab, §2](WILSON_PERIODIC_SLAB.md#2-a-periodic-tube-for-the-upper-bound). All required rectangles fit the cutoff since $D_*>10$. Trace powers with alternating disjoint slabs give $\|P^m-G\|\le b^{-10}$. A cut with missing marks has squared mass at most $2b^{-10}$ for any unit eigenvector of ratio at least $1/2$. The regular path has the constant spatial background $A$ and seam signs from the first corner, with identity reference in time. The time interval here already has length $N$, so no folding is needed.

Use the spatial high projection $Q$ for $\max|p_i|>\sigma=\ell^K/N$ with fixed large $K$, for example $K=20$. Denote the omitted count by $r=O(\ell^{3K})$ per scalar layer and put $v'=V-r$. The orbit lower bound in [the divergence calculation](WILSON_DIVERGENCE_GAUGE.md) lets us integrate the tube with the additional weight
$$
        \exp(-\|D_c^* Qz\|^2/2)
$$
and divide by its stated orbit normalization. Here $D_c$ is the gradient on all sites, including the two time boundaries. Its adjoint uses **full** counting weight. We keep both endpoint gauge integrals. In the original action the magnetic faces still receive half weight at either end. Denote that face norm by a prime and the spacetime curl by $\mathcal D$.

### Ordinary high Gaussian

In the unperturbed high quadratic form
$$
 \tfrac12\|\mathcal D Qz\|'^2+\tfrac12\|D_c^* Qz\|^2                 \tag{B}
$$
fix both high spatial endpoints. For one real spatial frequency with $s=\sqrt{\Lambda(p)}>0$ write $a$ for the unit longitudinal component at sites $0,\ldots,m$, $B$ for the time links and $\partial$ for the full time incidence matrix. Twice the longitudinal form is
$$
 \|\partial a-sB\|^2+\|s a+\partial^*B\|^2
   =\|\partial a\|^2+s^2\|a\|^2+
     \|\partial^*B\|^2+s^2\|B\|^2 .                                \tag{C}
$$
Thus the time-link precision is $s^2 I+\partial\partial^*$, with diagonal $2+s^2$ and off-diagonal $-1$ on $m$ entries. The corresponding sine basis vanishes at the two ghost sites. Each transverse component has twice the form $\|\partial a\|^2+s^2\|a\|'^2$. Once endpoints are fixed, **all three** spatial components have the same interior precision, with diagonal $2+s^2$ on $m-1$ sites. This equality gives scalar spatial link covariance after undoing the longitudinal decomposition.

Write $Qz=M+Y$ for the minimizing mean and centered fluctuations. The temporal mean vanishes. All spatial means interpolate harmonically between their high endpoints, with the same hyperbolic weights as in [the periodic slab, (S2)](WILSON_PERIODIC_SLAB.md#1-the-longer-comparison). In particular
$$
  \|M\|_\infty\le\ell^C,\qquad
  \sum_t\|(\mathcal D M)_t\|_2\le\ell^C\sqrt V .                   \tag{D}
$$
The first estimate follows by the maximum principle and the rectangular Fourier sum bound at both endpoints. For the second, the first endpoint multiplier at $t$ is $\sinh((m-t)\omega)/\sinh(m\omega)$. Multiplying by $s$ or differencing in $t$ gives $O(1/(1+t))$, uniformly in $s$. Use Parseval and the reversed estimate at the far end. The same bounds hold for equal-end minimizing paths with zero time links for the original curl energy, since their longitudinal part is constant in time and has zero curl.

### The nonlinear terms

Fix the low field $l=(1-Q)z$ in the tube, including the time links. Orthogonal Fourier partial sums give polylogarithmic sup bounds on $l$, $Qz$ and hence $Y$. By [the quaternion expansion (3)](WILSON_PERIODIC_PRESSURE.md#4-a-periodic-gaussian-upper-bound) and $1-\operatorname{Re}U\ge|\operatorname{Im}U|^2/2$, the scaled Wilson action is at least
$$
 \tfrac12\|\mathcal D z\|'^2+
       \langle\mathcal D z,c+R(z)\rangle'
       -\widetilde O(W/N^2),\qquad
 R(z)=B_A z+b^{-1/2}C(z,z).                                       \tag{E}
$$
The face field $c$ is constant in space and $\|c\|_\infty+\|R(z)\|_\infty=\widetilde O(1/N)$ on the tube. The operator $B_A$ has skew color blocks and $C$ uses ordered cross products. The discarded square has favorable sign. The Taylor remainder costs $\widetilde O(W[N^{-2}+b^{-1}])$ since the reference curvature itself was kept exactly.

The ordinary squared curl separates into high and low terms. Even a rapidly changing low spatial field in time causes no difficulty. Complete the square to bound
$$
 \tfrac12\|\mathcal D l\|'^2+
       \langle\mathcal D l,c+R(z)\rangle'\ge-\widetilde O(W/N^2).
$$
The high curl is perpendicular to $c$. The mean term against $R(z)$ is $\widetilde O(V/N)$ by (D), with no factor $\sqrt m$. This leaves only
$$
 \langle\mathcal D Y,R(M+l+Y)\rangle'.                            \tag{F}
$$
The [shell estimate](WILSON_SHELL_ESTIMATE.md) bounds the log of the Gaussian integral of the negative exponential of (F), restricted to the tube and normalized by the ordinary integral at fixed endpoints, by $\widetilde O(W/N^2+W/b)$. Its hypotheses hold by (C) and the sup bounds. It allows arbitrary deterministic $M+l$ in the indicated range. In particular no derivatives of this deterministic term enter the shell argument. Integrating over the low free coefficients costs $\widetilde O(mr)$ in log by their polynomial radii. We have obtained the ordinary integral (B) up to $\widetilde O(N^2)$ in log, uniformly before doing the endpoint gauge integrals.

## 3. Restoring the endpoint prices and determinants

For one endpoint take the scaled residual $a$ in the current frame. Its transverse high Gaussian price is $(Qa,L_m Qa)/2$. The transverse difference price between the endpoints is nonnegative. We need
$$
                     (u,L_m u)\le (Qa,L_m Qa)+\widetilde O(N^2).  \tag{G}
$$
The omitted spatial frequencies cost at most $C\sigma\|a\|^2=\widetilde O(N^2)$ by $L_m(s)\le Cs$. For the full equal-end price apply the change of frames in [the periodic slab, (S8)](WILSON_PERIODIC_SLAB.md#4-endpoint-gauges-and-the-diagonal-prices). It is a time-independent vertex gauge with any necessary common flat seam multiplication, acting on the entire trial path. Each layer of the minimizing path is polylogarithmically bounded by the spatial gradient projector and the maximum principle. Its residual stays in a polylogarithmic tube in the second frame by comparison with the endpoint. Hence in either frame each ordinary scaled face-curl length differs from the same scaled Wilson chord by $\widetilde O(1/N)$. The vector of these discrepancies on a layer costs $\widetilde O(\sqrt V/N)$ in norm. In the cross term use (D) for the equal-end path. The total comparison cost is
$$
              \widetilde O(V/N+mV/N^2)=\widetilde O(N^2),
$$
which proves (G) by minimality in the canonical frame. Applying only Cauchy–Schwarz over the whole slab would have lost a factor $\sqrt m$ here.

All remaining dependence of the ordinary bound on the endpoint gauges is through their high gradient coordinates. Apply the [endpoint density estimate](WILSON_DIVERGENCE_GAUGE.md) at each end, then extend the gradient integrals to all space. The new divergence determinant can be checked directly using (C). Let
$$
   A_s=s^2 I+\partial^*\partial,\qquad
   B_s=s^2 I+\partial\partial^* .
$$
The nonzero spectra of the two difference products agree and $\det B_s=\det A_s/s^2$. In one real mode of one color the longitudinal spatial and temporal integral, with endpoints now free, is
$$
 \frac{(2\pi)^{(2m+1)/2}}{\sqrt{\det A_s\det B_s}}
                 =(2\pi)^{(2m+1)/2}\frac{s}{\det A_s}.
$$
The inverse orbit weight contributes $\det A_s/(2\pi)^{(m+1)/2}$, since $\Delta_c$ has that time block. The two endpoint densities contribute $s^{-2}$ apart from the separate $H$ powers. Their combined factor is $(2\pi)^{m/2}/s$. In all high modes and colors this leaves $(\det_Q\Delta)^{-3/2}$ after the longitudinal kinetic normalization $(2\pi)^{-3mv'/2}$.

The $H$ exponent is $me-[(m-1)e+mV]+(m+1)V-2v'=e-V+2r$ with $e=3V$. The transverse factors are exactly the scalar kernels entering $\mathcal B_m$. Restoring the $O(r)$ omitted frequencies costs $\widetilde O(mr)$ in log, including the unmatched kinetic powers. The scalar mass correction on high modes costs $O(V/m^2)$ since $\sum_{p\ne0}1/\Lambda(p)=O(V)$. This finishes the upper estimate
$$
             G(x,y)\le\lambda^{-m}\mathcal B_m f(x)f(y)
                          \exp[\widetilde O(N^2)]                 \tag{H}
$$
on good cuts. All normalizations here use probability Haar. Common central seam changes in this calculation are made on the entire upper integral.

## 4. Lower bound and comparison of the two durations

The [moving reference and pinned chart](WILSON_GROWING_BOX_GAP.md#4-one-long-path-between-arbitrary-winding-signs) still work at $k=4\lceil\sqrt b/4\rceil$. Here $k\ge N$, $k/V=O(1)$ and $N\ell^C/\sqrt b$ is small for the fixed powers needed in the chart. The reference electric face in scaled units is $O(\sqrt b/(Nk))=O(1/N)$. Magnetic reference faces are $\widetilde O(1/N)$ by the spatial marks. The reference path accommodates all eight sign choices with vertex gauges on the actual endpoints. No sector has been identified with another.

**A sharper variance estimate at small $N$.** The bound $O(k^2/V)$ on the spatial zero mode used in the earlier lower chart would unnecessarily exclude cubes below $b^{1/3}$. The actual bound is $O(k/V)$. Use the dominating Gaussian obtained by adding the interior divergence penalty as in [the long bridge, §5](WILSON_GROWING_BOX_GAP.md#5-a-gauge-chart-for-the-long-bridge). At spatial zero the spatial-link precision is the time Dirichlet Laplacian. Every value is a sum of at most $k$ increments from zero, so its square is bounded by $k$ times the quadratic form. The variance bound follows by the variational characterization of the inverse diagonal. The time-link precision is the Neumann Laplacian with eigenvalue $k^{-2}$ on constants. At each coordinate the constant mode contributes $k^2/k=k$. For a mean-zero vector $w$ on those $k$ ticks,
$$
  |w_i|^2=\left|k^{-1}\sum_j(w_i-w_j)\right|^2
     \le k^{-1}\sum_j |w_i-w_j|^2\le k\|\partial w\|^2.
$$
The inverse diagonal is therefore at most $2k$ before multiplying by the spatial factor $1/V$. The nonzero spatial frequencies use the same bounded inverse sum as before. This gives a uniform variance bound down to $N=b^{1/6}$. All dimensions are polynomial, so the centered cutoff still costs at most a factor two.

Two further refinements are important at this duration.

1. In the endpoint rotation in (5) of the two-time argument, the curl discrepancy per layer is $\widetilde O(\sqrt V/N)$, including the endpoint corrections. Use (D) on the equal-end path of length $m$ to bound the linear cross term by $\widetilde O(V/N)$. The squared term costs $\widetilde O(mV/N^2)$. The change of price from $L_m$ to $L_k$ costs $O(\|u\|^2/m)$. Together these give $\widetilde O(N^2)$.
2. In the mean action of the long Gaussian, apply [the layer sum (S2)](WILSON_PERIODIC_SLAB.md#1-the-longer-comparison) at length $k$. Its proof is uniform in the duration. It includes the regulated temporal links of the lower chart. All centered contractions in (8) of the two-time argument cancel by the same color symmetries. Each remaining cross term pairs the mean curl with a field of layer norm $\widetilde O(\sqrt V/N)$, since the electric reference now has this bound too. Their combined cost is $\widetilde O(V/N)$. The squares, chart deficit and Taylor remainders cost $\widetilde O(kV/N^2+kV/b+bV/(N^2k))$.

The difference price $O(\|u'-v'\|^2/k)$ costs $\widetilde O(V/k)$. Since $k$ is comparable to $\sqrt b$ and $N\le\sqrt b$, these estimates give
$$
            T^k(x,y)\ge \mathcal B_k f(x)f(y)
                                \exp[-\widetilde O(N\sqrt b)] .    \tag{I}
$$

The scalar product calculation (10) in [the two-time argument](WILSON_GROWING_BOX_GAP.md#7-comparing-normalizations-at-different-durations) gives
$\log(\mathcal B_k/\mathcal B_m)=(k-m)\log\rho_N+\widetilde O(V/m^2+1)$.
The [improved periodic pressure estimate](WILSON_SHELL_PRESSURE.md) gives
$\log\lambda\le\log\rho_N+\widetilde O(V/N^2)$.
Its total log loss is $\widetilde O(kV/N^2)=\widetilde O(N\sqrt b)$. Thus (H) and (I) give the same pair of comparisons with $g=(\lambda^{-m}\mathcal B_m)^{1/2}f$ used in [the restricted Dirichlet argument](WILSON_GROWING_BOX_GAP.md#8-extracting-the-gap). That argument yields (A), including the easier branch $q^m<0.9$.

## 5. Consequences and limits

Choose $D_*>C_1+10$ also large enough for the small-field assumptions. Throughout (A), $-\log(1-q)=o(b)$. For example even cubes with $N\sim b^{0.49}$ are covered. On a clock with $\liminf b^{-1}\log(1/a)>0$ this implies
$$
               \frac{-\log q}{a}\ge\frac{1-q}{a}\longrightarrow\infty.
$$
The physical side $aN$ still goes to zero. The [neutral continuum test](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/neutral/target.md) involves exponentially larger sides.

There is a limit to just retuning $k$ in this proof. The two allowances $bV/(N^2k)$ for rotating the windings and $kV/N^2$ for accumulating the background and pressure errors have product $bN^2$. Their maximum is always at least $N\sqrt b$. This limit concerns the allowances alone. The true loss may be smaller. The rectangle cutoff also enters independently. Passing beyond this scale calls for a new comparison or a way to localize and cancel bulk losses.

The [tests](scripts/wilson_growing_box_gap.py) check the finite power bounds, the new scalar determinant and temporal bases, the long-path variance at spatial zero, and cancellation in clipped shell increments. The [Lean module](UnifiedTheory/Audit/WilsonGrowingBoxGap.lean) checks selected algebraic implications. Neither establishes the analytic hypotheses, the orbit identities on the Wilson measure or the continuum limit.
