# Fourth-order pin suppression for arbitrary gauge-invariant input

24 December 2026 AST · Proof for review · [W28-2A](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE28_PILLAR4_SYM27_WEIGHTED_EXIT_0649_AND_SQUARE_TUBE.md) · [Score criterion](WILSON_SCORE_WARD.md) · [Kernel audit](WILSON_SYM27_KERNEL_AUDIT.md)

## 1. A uniform cancellation

Take a four-dimensional periodic grid with every side at least four. Let $\nu$ be **any** gauge-invariant probability measure on links $B$ of $SU(2)$, $U(1)$, $O(2)$ or the quaternionic $\mathrm{Pin}(2)$. Use $\phi=\Re$ in the quaternion or circle models and $\phi=\tfrac12\operatorname{tr}$ for $O(2)$. Put
$$
 Z(V)=\int\exp\left(\kappa\sum_f\phi(V_f^{-1}B_f)\right)d\nu(B),
 \qquad \Phi=-\log Z .
$$
Haar normalization of a pin adds only a constant to $\Phi$. Unit angular derivatives use the unit sphere or unit circle metric. Uniformly in the input law, volume and all targets, as $\kappa\to0$,
$$
 \boxed{\displaystyle
 \|\nabla_e\Phi\|+\|\operatorname{Hess}_{ee}\Phi\|=O(\kappa^4),
 \qquad
 \|\operatorname{Hess}_{ef}\Phi\|=
 \begin{cases}
 O(\kappa^4)&\text{all }e,f,\\
 O(\kappa^8)&\operatorname{dist}(e,f)\ge4 .
 \end{cases}}                                                     \tag{1}
$$
Distance here means the minimum distance of the endpoints. Thus the proposed explanation just after equation (2.1) of W28-2A by a surviving second-order Abelian term cannot apply as stated. At bounded pin strength the numbers can still be very different. In particular the constants below are not useful bounds at $\kappa=0.92$. The power laws in (1) make no assumption on confinement, the spectrum, or the stiffness. They apply to the pushforward of any fine Wilson law by a gauge-equivariant block, including either connector convention in the kernel audit.

### Proof

Let $A_e$ be the endpoints and their nearest neighbors, and $T_e$ all edges incident to $A_e$. Thus $|T_e|\le128$. Tilt $\nu$ by all factors outside $T_e$ and normalize to a probability $\nu_o$. Its marginal at the tested links may be arbitrary, but it retains gauge invariance on $A_e$. For fixed $B$ integrate the factors in $T_e$ over independent Haar gauge rotations on $A_e$, setting the other vertex rotations to one. Denote this local integral by $F_e$. Up to a factor independent of $V_e$, $Z=\mathbb E_{\nu_o} F_e$.

Expand only the latter local exponential. At order $m$ a monomial uses at most $m$ different edges. Regard repeated factors on one edge as a single function with a power. A leaf vertex in $A_e$ can be integrated out to a constant independent of the target on its unique edge by Haar invariance. A tree component containing at most one vertex outside $A_e$ can be entirely removed this way. A path through $e$ connecting two exterior vertices needs at least $2+1+2=5$ edges. In a tree with several exterior vertices one can first remove the branches off their minimal connecting tree. This removes $e$ unless it lies on such a path.

There are no loops, parallel pairs or triangles. Through degree four the only surviving terms depending on $V_e$ are simple four-cycles containing $e$, with each edge occurring exactly once. These cycles are completely inside $A_e$. They include the straight winding circuit when the period in the direction of $e$ is four. The argument also applies to angular derivatives.

For details of uniformity, set $t=128|\kappa|\le1$. For the function and any one or two specified unit derivatives of the local integral, the Taylor remainder from degree five onward is at most
$$
          \sum_{m\ge5} m^2 t^m/m!\le e(1/6+1/24)t^5 .
$$
Indeed the undifferentiated factors and the indicated derivatives of each normalized trace are bounded by one. Jensen gives $F_e\ge1$ since each edge has at least one endpoint being integrated and $\int\phi=0$. Also $F_e=1+O(t^2)$. Thus logarithmic first and second derivatives involving $e$ are $O(\kappa^4)$ for a second edge also in $T_e$. For $f\notin T_e$, differentiating the exterior tilt instead introduces a bounded factor times $\kappa$ into a covariance. This proves the first bounds.

When $\operatorname{dist}(e,f)\ge4$, $A_e,A_f$ are disjoint and no edge joins them. Use the two patches simultaneously. Now the outside tilt is by the complement of $T_e\cup T_f$, and the gauge integrals factor as $F_e F_f$ even if some exterior vertices are shared. With
$$
 \pi(dB)=\frac{F_e F_f\,d\nu_o}{\mathbb E_{\nu_o}F_e F_f}
$$
the mixed Hessian in any pair of unit directions is exactly
$$
          -\operatorname{Cov}_\pi(\partial_e\log F_e,\partial_f\log F_f).
                                                                    \tag{2}
$$
Both arguments are uniformly $O(\kappa^4)$. This proves the last bound.

## 2. The coefficient and the remaining correlation

Orient a four-cycle $C$ and use the corresponding ordered products $B_C,V_C$. For the three groups other than $U(1)$ put $L_C=\phi(B_C)\phi(V_C)$ and $a=1/4$. For $U(1)$ put $L_C=\Re(B_C V_C^{-1})$ and $a=1/2$. Define
$$
             J_e(B,V)=a^3\sum_{C\ni e,\ |C|=4}\partial_e L_C .
$$
Each unoriented cycle is counted once. At a bivalent vertex the two matrices contract by
$\int\phi(Pg)\phi(g^{-1}Q)\,dg=a\phi(PQ)$.
For the two quaternion groups the second moment of the four coordinates is $I_4/4$, including for the equally weighted pair of orthogonal circles. For $O(2)$ use the four matrix entries or average separately over the two components. After three integrations, averaging conjugation at the last vertex gives the product of traces, except in the commutative circle case. In the quaternionic subgroup the common invariant imaginary subspace is zero, and averaging orthogonal conjugation on $2\times2$ matrices leaves only the scalar part. These computations give
$$
 \partial_e\log F_e=\kappa^4 J_e+O(\kappa^5),\qquad
 \partial_e^2\Phi=-\kappa^4\mathbb E_{\nu_o}\partial_e J_e+O(\kappa^5).
                                                                    \tag{3}
$$
The second formula includes the expectation over the one-patch exterior tilt. For distant links use the two-patch exterior tilt. Since $F_e F_f=1+O(t^2)$ uniformly, (2) becomes
$$
       \partial_e\partial_f\Phi
          =-\kappa^8\operatorname{Cov}_{\nu_o}(J_e,J_f)+O(\kappa^9).   \tag{4}
$$
At each fixed volume the Taylor coefficient at zero uses $\nu$ itself. In a uniform statement one must keep the exterior tilt. At $V=1$ for $SU(2)$, $\partial_e\phi(V_C)=0$ individually, improving the distant estimate to $O(\kappa^{10})$. In fact the same improvement applies to both disconnected groups in (3). At generic targets there is no such cancellation. A sum over unboundedly many distant links cannot be bounded just by the error per link in (4).

## 3. A family with a divergent absolute row

Here is a direct obstruction to deriving a uniform row estimate from gauge invariance and (1) alone. Use $SU(2)$ on even four-cubes of side at least six. Set $W_f=-1$ on direction-one links at odd second coordinate, and $+1$ elsewhere. Mix with equal weights the Haar gauge orbits of $1$ and $W$. One may independently average both orbits over the standard four center cuts, preserving the proof and imposing cut symmetry.

Take $V_f=i$ on the negative set of $W$, $V_f=1$ elsewhere, using imaginary units $i,j$ with $ij=-ji$. Vary all $n$ of these $i$'s along the same geodesic $i\exp(is)$. At $s=0$ the two component partition functions are equal and their log derivatives are opposite. Indeed multiplication by $W$, followed by global conjugation by $j$, sends this target at $s$ to the target at $-s$.

For the first component all plaquettes are identity, even after a cut. In (3) precisely the two plaquettes crossing the second axis incident to a selected edge have nonzero derivative of normalized trace, both $-1$. Thus for each such edge
$$
              \partial_e\log Z_1=-\kappa^4/32+O(\kappa^5).
$$
The error is uniform in the side length. At every sufficiently small fixed positive $\kappa$, the magnitude of the collective derivative is at least $n\kappa^4/64$. For each component separately the second derivative of the log integral is at least $-n\kappa$, by differentiating under the integral and dropping a variance. Taking the mixture adds the variance of the component derivatives. Consequently
$$
         (\log Z)''(0)\ \ge\ n^2\kappa^8/4096-n\kappa .
$$
Each diagonal entry has magnitude at most $\kappa+\kappa^2$ by the elementary derivative formula. Some absolute off-diagonal Hessian row therefore grows at least as $n\kappa^8/4096-2\kappa-\kappa^2$. This example is a gauge-invariant input with macroscopic phase correlation. It does not claim this behavior for the Wilson input. It isolates the estimate needed in (2) after the local cancellation.

