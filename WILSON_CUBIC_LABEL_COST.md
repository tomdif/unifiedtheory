# Transport cost for integer momentum labels on a fixed cube

28 December 2026 · Conditional proof for review · [Earlier return](WILSON_MOMENTUM_RETURN.md) · [Two lengths](WILSON_TWO_LENGTH_FOLD.md) · [Exchange clocks](WILSON_EXCHANGE_CLOCKS.md) · [Application](WILSON_PROGRESSION_TEST.md)

## 1. Uniform cost with two spectators

Use the real rectangular Wilson extraction, compatible refinements at a common bare coefficient, compact real bounds at every positive ratio, and marked comparisons of the first link. Take a reference spatial cube of positive physical side and use this side as unit. Write $p_j$ for pressure per four-volume with $j$ finite periods, after ordinary bulk subtraction. Put $K=1+p_4(1/2,1/2,1/2,1/2)$. For $U,V\ge1$ define the planar leading exponent
$$
        H(s)=sUV[p_3(U,V,s)-p_2(U,V)].
$$
Then uniformly in the two spectators
$$
       0\le sH(s)\le KUV/4\quad (s\ge1/2).                         \tag{1}
$$
Indeed [A76](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/exterior.md#4-all-thermal-weights-at-once) makes the product nonincreasing. At $1/2$ use ordinary pressure monotonicity. In particular (1) holds when $s$ is larger than both spectators.

On shrinking the remaining side from $r\ge1$ to 1, a level of physical energy $E$ above the ordinary vacuum yields a level of the **same integer translation indices** of energy at most
$$
                6rE+2KUV(1+\log r)^2 .                            \tag{2}
$$
Take a fixed finite translation modulus along each axis throughout and use the top exponent $\eta$ with the required residues. The ordered marked estimates [GBR1193–4](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../swarm/transfer/swap_labels.md) use the ordinary $H$ at the left reference point, with no cost in the modulus. They give local Lipschitz continuity and
$$
      |\eta'(s)|\le (H(z)-\eta(s))/(s-z)\quad(0<z<s)
$$
almost everywhere, simultaneously by first using countably many $z$. Put $L=1+\log r$. For $r>1$, $s\in[L,r]$, choose $z=s/L$. With $u=\log(r/s)$ and $X=(-s\eta(s))_+$, (1) gives
$$
     dX/du\le [X+KUV L^2/4]/(L-1).
$$
This holds also almost everywhere on the zero set. Integrate after adding $KUV L^2/4$ to $X$, over an interval of length at most $L-1$. At $s=L$ the result is $X\le3rE+KUVL^2/2$. Compare $L$ to 1 directly with left reference $1/2$. The new excitation cost is at most
$$
 (2L-1)(H(1/2)-\eta(L))\le L KUV+2X.
$$
This proves (2), which is immediate for $r=1$. Pass to increasing factorial moduli on the same labeled extraction. Only finitely many levels lie under the final cost at fixed geometry. Some level recurs for arbitrarily large moduli and has exactly the required indices by the [integer lift](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/../gap/transport.md#2-a-true-integer-lift-on-the-cube). Equivalently one can retain one modulus through all the following changes of axes and take this last step just once.

Suppose the initial spatial cube has physical side $r$ and scaled energy $e$, thus physical energy $e/r$. Applying (2) with $UV=r^2,r,1$ in this order costs at most
$$
 216r^2e+2K(36r^4+6r^2+1)(1+\log r)^2
       \le 216r^2e+86Kr^4(1+\log r)^2 .                            \tag{3}
$$
The improvement over a single secant for each side comes from using (1) throughout each change of length.

## 2. Progressions forced on the reference cube

Take a family of integer physical widths $r$ and parameters $Q\to\infty$ with
$$
    \ell=1+\log Q,\qquad P=1+Y(r/8;r,r,r),\quad
    P\le c_* Q^4/\ell^5,\qquad 1\le r\le C Q^2/\ell^{5/2}.           \tag{4}
$$
$Y$ is log ordinary trace in Perron units. For example use the usual $P\le1+C_0r^2$ and $Q=K_0\sqrt r(1+\log r)^{5/4}$ with fixed $K_0$ sufficiently large. A state on $(r,r,rs)$ of scaled energy $e_s$ and integer vector $\mathbf p$ yields a state on the reference cube at that same momentum with
$$
 E_{\rm ref}\le
 216r^2[6s e_s+2P(1+\log s)^2]+86Kr^4(1+\log r)^2                  \tag{5}
$$
for $s\ge16$, by [the long-side calculation](WILSON_MOMENTUM_RETURN.md#2-a-logarithmic-cost-for-a-long-aspect) and (3).

In the two cases below a failure forces a whole list on the reference cube. There is a nonzero vector $\mathbf p$ in the transverse plane such that for **each** $1\le j\le J_*$ there is an electric-neutral state with
$$
           \mathbf k=2j\mathbf p,\qquad
           E_{\rm ref}\le C_*(Q/\ell)^8 .                          \tag{6}
$$
The index vector and the extraction may depend on the failure, while $C_*$ is uniform along the family, allowed to depend on its fixed constants. Each finite list is obtained on one extraction. The two horizontal axes are interchangeable.

**Polynomial lengths.** Fix $d\ge 8$, take $\delta=Q^{-d}$ and $B$ as in [the two-length comparison](WILSON_TWO_LENGTH_FOLD.md#1-sufficient-conditions). Suppose a nonzero transverse momentum with zero long index has a level at $B$ of scaled energy at most $200\delta$. One may restrict to a single short-axis line. Use $J_*=\lfloor Q^{d/8}\rfloor$. Apply [the radial harmonic bound](WILSON_MOMENTUM_RETURN.md#4-creating-many-labeled-states-from-one) to obtain levels at $j\mathbf p$ of scaled energy at most $200j^2\delta$. The dyadic bound there gives
$$
 B\le C_d(1+P Q^{(d-1)/2})\ell,\qquad
 B j^2\delta\le C_d(Q^{-3d/4}+P Q^{-d/4-1/2})\ell .
$$
Hence (5) costs $O_d((Q/\ell)^8)$ for each one.

**Variable final length.** Use $S_0,\ldots,S_J=B$ and the weak $G_0$ tests of [the exchange-clock proof](WILSON_EXCHANGE_CLOCKS.md#2-transport-with-a-weaker-gap-and-counting-at-a-later-clock). Here the stopping index may be arbitrary with $B/S_0\to\infty$. Suppose at $B$ there is a **neutral** level with zero long index, nonzero transverse momentum and scaled energy at most $2^{26}P/B$. Take $J_*=\lfloor B^{1/10}\rfloor$. The radial harmonics and the folded coefficient transport preceding and following (3) of that proof give levels at $S_0$ of scaled energies at most $2^{18}P/S_0$ at $j\mathbf p$. Only the intermediate weak gap estimates are used for this step. In particular we do **not** use the last inequality of (3) there, which restricted the stopping index. As $Q^{40}\le S_0\le256Q^{40}$, (5) again gives the asserted order, uniformly in $B$.

Finally, at the reference cube choose any simultaneous electric and momentum eigenvector for each returned label and use the radial harmonic of order two. The function $|f|\exp(2i\arg f)$ in the vacuum probability space doubles momentum, kills all $\mathbb Z_2$ electric characters, has the same norm, and costs at most four times the Dirichlet energy. On the lattice use the variational principle and $n(1-e^{-E/n})\to E$. At fixed $Q$ no alias of the doubled integer indices survives along refinement. This proves (6) without needing any assertion that continuation of the chosen momentum branches preserved their electric character. The reasoning also handles liminf failures by first taking a subsequence realizing the offending finite-energy level and stabilizing its indices.

