# A conditional seam energy test for opposite Wilson cuts

[Average-cut criterion](WILSON_AVERAGE_CUT.md) · [Two-replica interfaces](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_clock.md) · [Finite checks](scripts/wilson_seam_score.py) · [Record](data/wilson_seam_score.json)

The opposite-cut cost admits an upper bound by the **one-sided log moment of a conditional energy**. The two interfaces in the measurement always have identical couplings. Any finite bound on the scale average of the integrated log moment suffices under the hypotheses of the [average-cut argument](WILSON_AVERAGE_CUT.md#3-selection-at-a-bounded-physical-size). There is also a test using one finite moment and a version allowing rare events with unbounded exponential moments along refinement.

The starting point is the electric interface of the [companion comparison (GBR1000–02)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_clock.md). Its arclength estimate calls for a small integrated standard deviation to obtain a high purity. Here an exact entropy identity for the two choices of wiring gives a bound on the **logarithm** of the purity. The finite Wilson estimate in §5 still grows with the cut volume. No bounded macroscopic response is proved.

## 1. The experiment on integer ticks

Use the ordinary four-dimensional periodic isotropic $SU(2)$ Wilson coefficient $b$ multiplying the real part of each plaquette in unit-quaternion notation. At scale $j$ of the [average-cut test](WILSON_AVERAGE_CUT.md#1-what-to-measure), let $n=n_j$ be divisible by four, $q=n/4$ and $m=j+1$. Hold the three spatial lengths $(n,n,mn)$ fixed. With unnormalized spatial transfer $K$, including the gauge projection, put
$$
 z(s)=\operatorname{Tr} K^s,\qquad C_j=\log z(2q)-\tfrac12\log z(4q).
$$
The time length in each of two replicas is $2q=n/2$. Set $T=K\otimes K$, and let $S$ interchange the two copies on one spatial slice. Use two modified temporal steps and keep all other steps unchanged.

On a modified step write $X^i,Z^i$ for the lower and upper spatial links in copy $i$. Introduce independent probability Haar frames $h_i,g_i$ at each spatial vertex on this step. For link $e=(v,w)$ set
$$
 x_{ie}=h_i(v)X_e^i h_i(w)^{-1},\qquad
 z_{ie}=g_i(v)Z_e^i g_i(w)^{-1}.
$$
Use the usual spatial half weights and the electric log weight
$$
 b\sum_e[(1-t)(x_{1e}\cdot z_{1e}+x_{2e}\cdot z_{2e})
                  +t(x_{1e}\cdot z_{2e}+x_{2e}\cdot z_{1e})].
$$
The integrated step is $B_t$. The use of the same frames in all four terms preserves gauge invariance. The derivative of the electric log weight is the observable
$$
 D=-b\sum_e(x_{1e}-x_{2e})\cdot(z_{1e}-z_{2e}),\qquad
 |D|\le R=4bM,\qquad M=3mn^3 .                                  \tag{1}
$$
At $t=0$ the relative frames give independent ordinary temporal connectors. By exchange of the frames and copies,
$$
 B_0=T,\quad B_1=ST,\quad B_t^*=B_t,\qquad B_{1-t}=SB_t=B_t S.
$$

Choose $a=\lfloor(q-1)/2\rfloor$, $c=q-1-a$ and $A_t=T^a B_t T^c$. Treat $A_t$ as a real kernel on two bounding **double cuts** $W$, using product Haar on their links. Each amplitude contains $q$ steps. Glue it to the reverse amplitude, so that
$$
 \langle A_t,A_u\rangle_{\rm HS}
       =\operatorname{Tr}(B_t T^{2c} B_u T^{2a}).
$$
The step spacings are $2a+1,2c+1$. For odd $q$ both equal $q$. For even $q$ they are $q-1,q+1$. This small change of seam positions keeps the cuts exactly $q$ ticks apart and uses only integer transfer powers. At the corners the seam positions do not matter because $S$ commutes with $T$. In particular the identical corners give $z(2q)^2$, and the mixed corners give $z(4q)$ by $\operatorname{Tr}(S(H\otimes H))=\operatorname{Tr}H^2$. This avoids requiring a pointwise nonnegative kernel of a fractional power.

## 2. Exact entropy and the score

Write $N_t=\|A_t\|_{\rm HS}^2$, $v_t=A_t/\sqrt{N_t}$ and $d\mu_t=v_t^2\,dW$. This is the law of the bounding cuts for two **identical** seams at strength $t$. In that experiment let $D_0,D_1$ be (1) at the two seams. Define
$$
 F_t(W)=\mathbb E_{t,t}[D_0\mid W]-\mathbb E_{t,t}D_0
       =\partial_t\log v_t(W).                                    \tag{2}
$$
Indeed, conditional on $W$, the two arcs are independent and one is the reversal of the other. Differentiating a single amplitude gives the common conditional mean, and $(\log N_t)'/2$ is its unconditional mean. In particular
$$
 \mathbb E_{\mu_t} F_t=0,\qquad
 \mathbb E_{\mu_t} F_t^2=\operatorname{Cov}_{t,t}(D_0,D_1).
$$
All differentiations are of positive smooth finite-volume integrals on compact spaces. Formula (2) projects out the fluctuations within one arc at fixed bounding cuts.

Consider the auxiliary probability and its normalizer
$$
 L(t)=-\log\langle v_t,v_{1-t}\rangle,\qquad
 d\rho_t=e^{L(t)}v_t v_{1-t}\,dW .
$$
Since $v_{1-t}=Sv_t$ with the swap on the first bounding cut, $\rho_t$ is invariant under that swap. The logarithm of $v_{1-t}/v_t$ is odd under it. Thus
$$
 \begin{aligned}
 L(0)&=2 C_j,\qquad L(1/2)=0,\qquad L(t)\ge0,\\
 D_{\rm KL}(\rho_t\Vert\mu_t)&=L(t),\qquad
 \mathbb E_{\mu_t}\left(\frac{d\rho_t}{d\mu_t}\right)^2=e^{2L(t)},\\
 -L'(t)&=2\,\mathbb E_{\rho_t}F_t .
 \end{aligned}                                                    \tag{3}
$$
For the last line differentiate $\langle v_t,Sv_t\rangle$. Both terms have the same sign. The mixed experiment $\rho_t$ occurs only in the proof.

## 3. Any finite one-sided log moment

For fixed $\lambda>0$ put
$$
 \mathcal M_\lambda(t)=\log\mathbb E_{\mu_t}e^{\lambda F_t},\qquad
 B_j(\lambda)=\int_0^{1/2} \mathcal M_\lambda(t)\,dt.
$$
Jensen applied under $\rho_t$ to $e^{\lambda F_t}d\mu_t/d\rho_t$, followed by (3), gives
$$
 -L'(t)\le\frac{2}{\lambda}(L(t)+\mathcal M_\lambda(t)).
$$
Multiply by $e^{2t/\lambda}$ and integrate toward $1/2$. Since $\mathcal M_\lambda(t)\ge0$,
$$
 \boxed{\quad C_j\le \frac{1}{\lambda}\int_0^{1/2} e^{2t/\lambda}\mathcal M_\lambda(t)\,dt
             \le \frac{e^{1/\lambda}}{\lambda}\, B_j(\lambda).\quad} \tag{4}
$$
No sign assumption on the mixed-seam covariance or on $L'$ was used. With the same coefficient on each reference and the same ordered upper limits $\mathcal U$ as in the average-cut argument, it suffices for one fixed $\lambda>0$ to establish
$$
       \liminf_{N\to\infty}\mathcal U\,
               \frac1N\sum_{j=1}^N B_j(\lambda)<\infty .           \tag{5}
$$
The [finite propagation and field hypotheses](WILSON_AVERAGE_CUT.md#3-selection-at-a-bounded-physical-size) there are still needed for a field conclusion.

## 4. Finite moments and rare events

For $p\ge2$ define $J_{j,p}=\int_0^{1/2}\|(F_t)_+\|_{L^p(\mu_t)}\,dt$. Interpolating the first and second moments of $d\rho_t/d\mu_t$ in (3) gives its $L^{p/(p-1)}$ norm at most $e^{2L(t)/p}$. Hence
$$
 \frac{d}{dt} e^{-2L(t)/p}
      \le \frac4p \|(F_t)_+\|_{L^p(\mu_t)},\qquad
 \boxed{\quad e^{-4C_j/p}\ge1-\frac4p J_{j,p}.\quad}              \tag{6}
$$
For example a common strict bound $J_{j,p}\le(1-\delta)p/4$ with $\delta>0$ gives $C_j\le(p/4)\log(1/\delta)$. This needs only one fixed power. The checker uses an upper estimate with both signs.

A second version takes account of rare scores which may prevent uniform exponential integrability. For $H>0$ put
$$
 \mathcal M_{\lambda,H}(t)=\left(\log\mathbb E_{\mu_t}e^{\lambda\min(F_t,H)}\right)_+,
 \qquad R_H(t)=\|(F_t-H)_+\|_{L^2(\mu_t)} .
$$
Assume for each fixed $j$ that
$$
 b_j=\sup_{H>0}\mathcal U\int_0^{1/2} \mathcal M_{\lambda,H}(t)\,dt<\infty,
 \qquad
 \lim_{H\to\infty}\mathcal U\int_0^{1/2} R_H(t)\,dt=0 .
$$
Then $\mathcal U C_j\le e^{1/\lambda} b_j/\lambda$. Indeed (3) gives
$$
 -L'\le 2(L+\mathcal M_{\lambda,H})/\lambda +2e^L R_H .
$$
Fix $K>2e^{1/\lambda} b_j/\lambda$. If $L$ first reaches $K$ while moving backward from $1/2$, the integrating factor up to that point bounds $K$ by
$$
 2e^{1/\lambda}\Big[\lambda^{-1}\int_0^{1/2} \mathcal M_{\lambda,H}
                            +e^K\int_0^{1/2}R_H\Big].
$$
Choose $H$ large at fixed $K,j$, making the ordered upper limit of this expression strictly smaller than $K$. The crossing is excluded eventually. Let $K$ decrease to the claimed threshold and divide by two. Thus a bounded subsequential average of the $b_j$ suffices. This argument permits mesh-dependent spikes with vanishing second-moment tails even when the untruncated exponential test fails.

## 5. Unconditional finite Wilson estimates

Put $h(t)=\log(N_t/N_0)$. It is convex with $h(0)=h(1)=0$ and $h(1-t)=h(t)$. Indeed it is a log partition for a linear perturbation. Conditioning its second derivative on $W$ gives
$$
 h''(t)=\operatorname{Var}_{t,t}(D_0+D_1)
       \ge4\mathbb E_{\mu_t} F_t^2 .
$$
At zero coupling between replicas, in each copy simultaneous local rotation of $h_i,g_i$ at a vertex preserves the electric density. The framed quaternion on an edge between distinct vertices therefore has mean zero. The copies are independent, so both crossed terms of (1) average to zero at $t=0$. The remaining two dot products are bounded by one. Hence $h'(0)\ge-4bM$ and
$$
 \int_0^{1/2}\mathbb E_{\mu_t} F_t^2\,dt\le bM,\qquad
 \int_0^{1/2}t\,\mathbb E_{\mu_t} F_t^2\,dt\le -h(1/2)/4 .
$$
For $0\le t\le1/2$, Jensen given $W$ and Cauchy–Schwarz for the two amplitudes also give
$$
 \mathcal M_{1/2}(t)\le
 \log\frac{\langle A_t,A_{t+1/2}\rangle}{N_t}-h'(t)/4
 \le \frac{h(t+1/2)-h(t)}2-h'(t)/4 .
$$
Symmetry cancels the first difference on integration. In particular
$$
 B_j(1/2)\le -h(1/2)/4\le C M\log(2+b) .                          \tag{7}
$$

For the last inequality consider the two independent replicas at $t=0$, retaining the frames at both seams. Partition $S^3$ into at most $C\delta^{-3}$ cells of chord diameter at most $\delta=(1+b)^{-1/2}$, using a maximal separated net and the Haar ball volume. In each replica record the cells of the lower and upper framed links at both seams, a total of $4M$ cells. By independence and Cauchy–Schwarz the two lists agree with probability at least $(C\delta^{-3})^{-4M}$. On agreement both seam derivatives are at least $-bM\delta^2$. The partition ratio $e^{h(1/2)}=\mathbb E_{0,0}e^{(D_0+D_1)/2}$ is therefore at least $e^{-M}(C\delta^{-3})^{-4M}$. This proves (7). Its volume dependence is the remaining obstacle to (5). An estimate on the response of the conditional mean in (2), beyond replacing it by the raw interface energies, is needed to use this route at macroscopic scales.

## 6. Finite verification

The [checker](scripts/wilson_seam_score.py) uses a two-state scalar-spin transfer $K(x,z)=\exp(\beta xz)$ for $x,z=\pm1$ and $\beta=\log(3/2)$, with the same linear replica seam and no frames. It tests $q=2,3,4,5$, including an offset zero. At 128 panel midpoints and both endpoints it checks the trace and kernel formulas, the conditional score, the covariance and all three lines of (3) by Arb enclosures. The cost is independently computed from powers of $K$.

For rigorous quadrature set $R=4\beta$ in this example. On the whole interval $|F_t|\le2R$. Also $|\partial_t F_t|\le2R^2$ because $\partial_t^2\log A_t$ is a conditional variance in $[0,R^2]$ and $h''/2\in[0,2R^2]$. The derivative of $\log\mu_t$ is $2F_t$ in fixed reference measure. Thus $\mathcal M_\lambda$ has Lipschitz constant at most $4R+2\lambda R^2$. The $L^4(\mu_t)$ norm of $F_t$ has Lipschitz constant at most $4R^2$ by differentiating $F_t\mu_t^{1/4}$ in fixed reference measure and applying the triangle inequality. For a function of Lipschitz constant $D$, panel width $\Delta$ and total length $1/2$, midpoint integration costs at most $D\Delta/8$. The checker includes this allowance for both bounds and verifies (4) at $\lambda=1/2$ and (6) at $p=4$.

Run `python3 -B scripts/wilson_seam_score.py` for deterministic JSON, optionally with `--write` to regenerate the [record](data/wilson_seam_score.json). This tests a finite transfer identity. The examples contain no numerical estimate for a macroscopic Wilson torus.
