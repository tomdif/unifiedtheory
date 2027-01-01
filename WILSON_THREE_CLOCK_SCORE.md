# A direct upper bound from ordinary plaquette covariances at three clocks

[Fixed rectangles](WILSON_RECTANGLE_DEFICIT.md) · [Entropy comparison and local controls](WILSON_LOCAL_SUPPRESSION.md) · [Exact checks](scripts/wilson_rectangle_deficit.py) · [Shift subtraction](WILSON_SCORE_TRANSPORT.md) · [Single-clock response](WILSON_PURITY_RESPONSE.md)

The log ratio at clocks $n,2n,4n$ can be bounded by ordinary plaquette covariances measured **only at those clocks** as the common bare coefficient varies. The estimate is finite, uses all sectors, and does not involve the Perron eigenvalue or a change of action on marked steps. The required integral at high coupling remains open.

For the dyadic boxes an explicit sufficient input is $\limsup_j j\,\mathcal U\max_X I_X^2<1/66$ with $I_X$ defined in §3. The weighted condition there needs that rate on only five of the ten shapes.

## 1. A bound on one spatial triple

Take a fixed periodic spatial lattice with $V$ sites, ordinary isotropic $SU(2)$ Wilson coefficient $\beta$, and even $n\ge4$. Write $Z(t)=\operatorname{Tr}K_\beta^t$ with the symmetric transfer. On each temporal step $i$ let $M_i$ be the sum of real temporal plaquette parts plus half the spatial plaquette sum on each end. Define
$$
 C_t(\beta)=\operatorname{Cov}_{t,\beta}(M_0,M_{t/2}),\qquad
 D(\beta)=2\log Z(n)+\log Z(4n)-3\log Z(2n).
$$
Both are nonnegative. The first is a reflected covariance, and the second follows from log convexity. For $n,2n,4n$ put
$$
 G(\beta)^2=2(\sqrt{C_n}+\sqrt{C_{2n}})^2+
              16(\sqrt{C_{2n}}+\sqrt{C_{4n}})^2,\qquad
 \Phi(d)=2\arccos e^{-d/2}.
$$
Then for $0\le\beta_0\le b$,
$$
 \boxed{\displaystyle
       |\Phi(D(b))-\Phi(D(\beta_0))|
                   \le n\int_{\beta_0}^b G(\beta)\,d\beta .}       \tag{1}
$$
In particular $D(0)=0$. When the resulting upper bound $h$ on $\Phi(D(b))$ is below $\pi$, this gives $D(b)\le -2\log\cos(h/2)=h^2/4+O(h^4)$ near zero. A common normalization of the transfer depending on $\beta$ cancels.

## 2. Proof at finite cutoff

Let $F_t=\log Z(t)$, $\mu_t=F_t'/t$ where prime means the coupling derivative. With $r_t=t/2-1$ and $K=K_\beta$, take Hilbert–Schmidt vectors
$$
 u_t=K^{t/2}/\sqrt{Z(t)},\qquad
 v_t=K^{r_t/2}(K'-\mu_t K)K^{r_t/2}/\sqrt{Z(t)} .
$$
Cyclicity and the [ordinary insertion identity](WILSON_LOCAL_SUPPRESSION.md#2-the-entropy-gradient-at-one-integer-clock) give $\|u_t\|=1$, $v_t\perp u_t$ and $\|v_t\|^2=C_t$. For a pair $s,t$ among the three clocks, put $l=(s+t)/2$. Then
$$
 A=\langle u_s,u_t\rangle=\frac{Z(l)}{\sqrt{Z(s)Z(t)}},\qquad
 \langle v_s,u_t\rangle=A(\mu_l-\mu_s).
$$
Subtract $A u_s$ from $u_t$ in the last inner product. Its remaining norm is $\sqrt{1-A^2}$. Apply Cauchy–Schwarz at both ends to get
$$
 |\mu_s-\mu_t|\le(\sqrt{C_s}+\sqrt{C_t})
                 \sqrt{\exp(F_s+F_t-2F_l)-1}.                  \tag{2}
$$
The intermediate $\mu_l$ cancels. No midpoint covariance is required. All compact integral differentiations and powers in the proof are well defined even at zero coupling. The half powers in $v_t$ can be taken by positive spectral calculus. One may replace $C_t$ by the smaller [controlled covariance](WILSON_LOCAL_SUPPRESSION.md#6-a-variational-subtraction-by-local-link-changes) independently at each clock, since the added insertion pairs to zero with every power used here.

Choose a supporting slope $a$ to the convex sequence $F$ at $2n$. Put
$$
 e_i=F_i-F_{2n}-(i-2n)a\ge0\quad(i=n,4n).
$$
Then $D=2e_n+e_{4n}$, and $F_i+F_{2n}-2F_{(i+2n)/2}\le e_i$ by the same support. Using (2) in
$$
 D'=2n(\mu_n-\mu_{2n})+4n(\mu_{4n}-\mu_{2n})
$$
and applying weighted Cauchy–Schwarz yields
$$
 |D'|^2\le n^2 G^2[2(e^{e_n}-1)+(e^{e_{4n}}-1)]
          \le n^2 G^2(e^D-1).
$$
The last inequality expands the product of three factors at least one. Since $\Phi'(d)=1/\sqrt{e^d-1}$ for $d>0$, integrate first for $\Phi(D+\epsilon)$ and send $\epsilon$ down to zero. This proves (1).

## 3. A sufficient physical bound using fixed shapes

Use the [ten spatial triples and signed coefficients](WILSON_RECTANGLE_DEFICIT.md#6-a-signed-comparison-of-local-correlations), with $V_X=v_X n^3$, and the physical hypotheses there. Set
$$
 I_X=\frac n{\sqrt{v_X}}\int_{\beta_0}^b G_X(\beta)\,d\beta .
$$
In terms of $W_{X,t}=t^5 C_{X,t}/V_X$, the integrand including the prefactor is the Euclidean norm of
$$
 \left(\sqrt2(\sqrt{W_{X,n}}+2^{-5/2}\sqrt{W_{X,2n}}),\
      4(2^{-5/2}\sqrt{W_{X,2n}}+4^{-5/2}\sqrt{W_{X,4n}})\right).
$$
As a spatial correlation $C_{X,t}/V_X$ is the sum over displacements of the connected two-point function of the bounded local plaquette score at one site.

Take $\beta_0=0$, or any initial coupling with $\mathcal U D_X(\beta_0)=0$ for each fixed index and shape. For any $0<\alpha\le1$ a sufficient condition for separation of zero from positive spectrum is
$$
 \boxed{\displaystyle
   \mathcal U\max_X I_X^2=O(j^{-\alpha}),\qquad
   \limsup_j j\,\mathcal U\!
           \sum_{X:c_X>0} c_X v_X I_X^2<4\alpha .}             \tag{3}
$$
Only five triples enter the second requirement, $112,114,124,224,444$. In particular
$$
             \limsup_j j\,\mathcal U\max_X I_X^2<1/66             \tag{4}
$$
suffices, since the positive weights sum to $264$. The upper limits are taken at each fixed shape with mesh refinement first. No uniformity across all growing sizes at a single cutoff is assumed.

Indeed (1) gives $D_X(b)\le (1+o(1))v_X I_X^2/4$ in upper limits on a common extraction, using the small-angle estimate after removing the initial contribution. The first bound in (3) gives $\max_X D_X=O(j^{-\alpha})$. For the second, drop all nonpositive terms in the [signed identity (13)](WILSON_RECTANGLE_DEFICIT.md#6-a-signed-comparison-of-local-correlations). It gives $\limsup j(Q_{j+1}-Q_j)<\alpha$. The proof of (14) there now applies.

The [low-coupling estimate](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval) makes the integral from zero through any fixed $\beta_*<1/18$ vanish in these limits. Under the additional [Gemini Route C inputs](WILSON_SWARM_819.md) this holds through $0.819$. In applying that proof to fixed shapes, the shortest spatial side is at least $n$, so the earlier clock $t/2-1$ may exceed it. In the trace bound use $\min(n,t/2-1)$ by monotonicity in the clock. The polynomial factors in $n$ are absorbed by the resulting exponential. No estimate of (3) above these intervals has been proved here.
