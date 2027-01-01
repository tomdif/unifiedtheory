# Conditioning the Wilson period comparison on a later cut

[Strip comparison](WILSON_RECORD_UPPER.md) · [Reflected increment](WILSON_REFLECTED_INCREMENT.md) · [Companion product affinity](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/affinity.md)

The brief experiment below bounds the information lost over one physical time step. Draw opposite cuts of a shorter Wilson ring. Pass the second cut through the **actual long-ring conditional law** for one step. Compare the resulting pair with two independent long-ring cuts. The fidelity of this pair yields a positive integral upper bound. Its operator version is also a pressure of nonnegative bridge defects. Either can cancel an extensive contribution from information transmitted unchanged through the later cut.

The finite bounds use the Wilson transfer at its given coefficient. The spectral consequence uses the separate analytic and field assumptions specified in §3. The required exponential upper estimate for the actual action is open. Even a prescribed bound just short of exponential cannot suffice on the basis of positivity and the ordinary time traces alone, as illustrated in §§5–6.

## 1. Two periods and one channel

Use the ordinary spatial cut with product Haar reference and the symmetric, pointwise positive, positive semidefinite Wilson transfer $K$ in Perron units. Write $K_j=K^j$, $D_j(x)=K_j(x,x)$, $Z_j=\operatorname{Tr}K_j$, $Y(j)=\log Z_j$. The long ring has $s$ ticks. For $r,u>0$, $r+u<s$, the three cuts $X,Y_0,Z$ at $0,r,r+u$ have density
$$
 P(x,y,z)=K_r(x,y)K_u(y,z)K_{s-r-u}(z,x)/Z_s.
$$
Write $\mu=D_s/Z_s$ for their common marginal and
$$
 L_u(y,z)=K_u(y,z)K_{s-u}(y,z)/D_s(y)
$$
for the actual channel from $Y_0$ to $Z$. Define a second experiment $R$ and its $(X,Z)$ law $\nu$ by
$$
 R(x,y,z)=K_r(x,y)^2 L_u(y,z)/Z_{2r},\qquad
 B(x,z)=\left(\int K_r(x,y)^2 L_u(y,z)\,dy\right)^{1/2},
 \qquad \nu(x,z)=B(x,z)^2/Z_{2r}.
$$
Here the squares of kernel values are pointwise, including the square root in $B$. All auxiliary rings have the same spatial sides and couplings.

For affinity $A(\eta,\xi)=\int\sqrt{d\eta\,d\xi}$ set
$$
 \begin{aligned}
 G_\mu(r,u)&=Y(2r)+2\log A(\nu,\mu\otimes\mu)
       =2\log\langle\sqrt\mu,B\sqrt\mu\rangle,\\
 G_{\rm op}(r,u)&=2\log\|B\|_{2\to2},\\
 G_{\rm m}(r,u)&=Y(2r)-
     \inf_{\sigma_X=\sigma_Z=\mu}
        \{D(\sigma\|\nu)+D(\sigma\|\mu\otimes\mu)\}.
 \end{aligned}                                                     \tag{1}
$$
Here $D$ on probability laws denotes relative entropy. On a finite alphabet the infimum amounts to scaling the positive matrix $B(x,z)\sqrt{\mu(x)\mu(z)}$ to have both marginals $\mu$. Indeed one minimizes twice the relative entropy to its normalization. A minimizer exists by compactness, has all entries positive by mixing towards $\mu\otimes\mu$ at any zero, and row and column multipliers give the scaling. The integral definition does not require a scaling theorem.

Put $J(r,u)=I_P(X;Y_0\mid Z)$, $\Delta_v=Y(s-v)-Y(s)$. The finite bounds are
$$
 \boxed{\quad
 J(r,u)-2\Delta_{r+u}
 \ \le\ G_{\rm m}(r,u)\ \le\ G_\mu(r,u)
 \le\ G_{\rm op}(r,u)\ \le\ Y(2r).
 \quad}                                                           \tag{2}
$$
The operator quantity is nonnegative. The first two quantities in (1) can be evaluated without a Perron function. For raw transfer normalization replace $Y(2r)$ by
$\log Z_{2r}^{\rm raw}-(2r/s)\log Z_s^{\rm raw}$ in affinity formulas, or subtract $(2r/s)\log Z_s^{\rm raw}$ from the raw log squared norms or matrix element. This shifts (1) by $-(2r/s)Y(s)$, negligible per volume in §3.

## 2. Proof and exact remainder

Let $H_j=\mathbb E_s\log K_j(X_0,X_j)$ and $\delta_v=H_{s-v}-H_s$. Then
$$
 0\le\delta_v\le\Delta_v.
$$
The lower bound is the averaged divergence of the long-ring $v$-step conditional law from the Perron transition $K_v(x,y)\psi(y)/\psi(x)$, where $\psi$ is the positive Perron function. For the upper bound use $K_{s-v}(x,y)^2\le D_{s-v}(x)D_{s-v}(y)$ and Jensen on $\mathbb E_\mu\log(D_{s-v}/D_s)$. This is the [strip comparison, §1](WILSON_RECORD_UPPER.md).

Taking expectations of the logarithms of the displayed densities gives
$$
 \begin{aligned}
 J(r,u)&=H_r-H_{r+u}-H_{s-u}+H_s,\\
 D(P\|R)&=-H_r+H_{s-r-u}+H_s-H_{s-u}-Y(s)+Y(2r),\\
 I_P(X;Z)&=H_{r+u}+H_{s-r-u}+Y(s)-2H_s.
 \end{aligned}
$$
Hence, with $\rho=P_{XZ}$, $a_0=A(\nu,\mu\otimes\mu)$ and
$\tau(x,z)=\sqrt{\nu(x,z)\mu(x)\mu(z)}/a_0$,
$$
 \begin{aligned}
 J+D(P\|R)+I_P(X;Z)&=Y(2r)+2(\delta_{r+u}-\delta_u),\\
 D(\rho\|\nu)+D(\rho\|\mu\otimes\mu)&=2D(\rho\|\tau)-2\log a_0,\\
 \boxed{\displaystyle
 J=G_\mu+2(\delta_{r+u}-\delta_u)
     -2D(\rho\|\tau)
     -\mathbb E_\rho D(P_{Y_0|XZ}\|R_{Y_0|XZ}).}                    \tag{3}
 \end{aligned}
$$
The last line uses the chain rule. Retaining the marginal constraint in the second line gives $J\le G_{\rm m}+2(\delta_{r+u}-\delta_u)$. The remaining upper comparisons follow from the unit norm of $\sqrt\mu$ and $\|B\|_{\rm HS}^2=Z_{2r}$.

In the terminology of [D126–128](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/affinity.md), let $\Lambda$ be the largest affinity with any product law. By positivity this is the operator norm of the square root of the joint density, since the two nonnegative unit vectors are precisely square roots of probability densities. The short antipodal pair $\nu_0=K_r(\cdot,\cdot)^2/Z_{2r}$ has $\Lambda(\nu_0)=Z_{2r}^{-1/2}$. Thus
$$
 G_{\rm op}=2\log\frac{\Lambda(\nu)}{\Lambda(\nu_0)}\ge0 .
$$
The inequality follows by applying the channel $L_u$ to both hypotheses. Likewise applying separate channels to $X,Z$ in the numerator gives a valid, possibly larger, bound. In the fixed-reference formula one must pass $\mu\otimes\mu$ through the same channels. Also $B_{r+r',u}\le K_{r'} B_{r,u}$ pointwise by Minkowski in the $y$ variable with weight $L_u(y,z)$, so $G_{\rm op}$ decreases weakly in $r$ at fixed $u,s$.

## 3. Ordered clocks and spectral consequence

Take $s=PD\in4\mathbb N$, with spatial side $P$ in physical units and $D$ ticks per unit. For integers $1\le a\le q$ let $h=q-a+1$, $r=aD$, $u=hD$, and take $P>q+1$, $P>2a$. By [D251–252](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/loss.md), $H_j$ is convex in the tick index. The interior second differences are conditional informations with an extra cut, and the last one is $J(s-2,1)$. Consequently
$$
 \begin{aligned}
 h J(qD,D)&\le \sum_{i=a}^q J(iD,D)
     =J(r,u)+\delta_u-h\delta_D\\
 &\le G_{\rm m}(r,u)+2\Delta_{r+u},\\
 0\le\Delta_{r+u}&\le \frac{r+u}{s-2r}\,[Y(2r)-Y(s)]
                  \quad\text{if }s-r-u\ge 2r .                    \tag{4}
 \end{aligned}
$$
The second line uses the signed correction in (3) before dropping errors. The last follows from convexity of the log trace.

Write $j(q)=\limsup_P\limsup_D J(qD,D)/P^3$ and
$g_\bullet(a,h)=\limsup_P\limsup_D G_\bullet(aD,hD)/P^3$.
Use the same-coefficient rectangular extraction and one-reference bound of [the pressure comparison, §1](WILSON_PRESSURE_DYNAMICS.md). For each fixed $a$ above the reference threshold, $Y(2aD)/P^3$ has ordered limit $2a\,p_1(2a)$. In particular the errors in (4) vanish after division by $P^3$ for each fixed $q$. For every such $a\le q$,
$$
 \boxed{\quad
 h j(q)\ \le\ g_{\rm m}(a,h)\ \le\ g_\mu(a,h)
       \le\ g_{\rm op}(a,h)\ \le\ 2a\,p_1(2a).
 \quad}                                                           \tag{5}
$$
The first four quantities only require a bounded ordered upper limit of $Y(2aD)/P^3$ and use no pressure identification. Taking $a$ near $q/2$ recovers $j(q)=O(q^{-2})$ under $p_1(t)=O(t^{-2})$.

Under the additional analytic hypotheses of [the reflected increment, §1](WILSON_REFLECTED_INCREMENT.md), a bounded fixed-size reading with limiting positive spectral weight $\gamma$ on $[v_0,v]$, $0<v_0<v$, forces $j(q)\ge c\gamma^2 e^{-2qv}$ at every fixed large integer $q$, with $c>0$ independent of $q$. In particular
$$
 g_\mu(q,1)\le \exp(-2m_*q+o(q))
$$
along a common unbounded sequence suffices to exclude such readings below $m_*$. The same holds with any upper bound from (5) divided by $h$, with $a$ allowed to depend on $q$. Under the reconstructed-field approximation and density assumptions there, this gives $E_H((0,m_*))=0$. No estimate of this exponential order for the Wilson integrals in (1) is derived here.


## 4. Positive integrals without Perron normalization

**A single conditional variance.** Set $k_x(y)=K_r(x,y)/\sqrt{\mu(x)\mu(y)}$ and let $L=L_u$ act from $z$ back to $y$, using its reversibility for $\mu$. Write $\mathbb E_{\mu^2}$ for independent $x,z$ with law $\mu$ on each. Put
$$
 M_0=\mathbb E_{\mu^2} Lk_x(z),\qquad
 T=\mathbb E_{\mu^2}
       \frac{L(k_x^2)(z)-(Lk_x(z))^2}
            {\sqrt{L(k_x^2)(z)}+Lk_x(z)} .
$$
Reversibility gives $B(x,z)^2=\mu(x)\mu(z)L(k_x^2)(z)$. Hence
$$
 \boxed{\qquad
 0\le 2\log(1+T/M_0)-G_\mu=-2\log M_0\le 2\Delta_r .
 \qquad}                                                         \tag{6}
$$
Indeed $M_0=\langle\sqrt\mu,K_r\sqrt\mu\rangle\le1$. Under the actual long-ring pair at lag $r$, the mean of $Z_s\sqrt{\mu(x)\mu(y)}/K_{s-r}(x,y)$ equals $M_0$, and the mean log equals $-\delta_r$. This gives the lower bound on $M_0$ by Jensen. Both $M_0$ and $T$ scale identically with $K_r$, so the nonnegative ratio $T/M_0$ uses ordinary raw integrals. In (5) the ordered upper limit of $2P^{-3}\log(1+T/M_0)$ is exactly $g_\mu$. The variance pays only for variation left inside the later-cut conditional law. This cancellation is useful even if the unconditioned log trace remains extensive. A bound on typical samples of the ratio's integrand would still require control of its tails.

**A pressure of bridge defects.** For the operator upper bound put $C=BB^*$. On a ring of $2rM$ ticks, read $M$ successive pairs of endpoints $x_i,x_{i+1}$ at separation $2r$, with $x_M=x_0$. Let $y_i$ be the intervening midpoints. Independently given the midpoints draw $z_i$ with density $L_u(y_i,\cdot)$ from the original long-ring geometry. For one such interval let
$$
 W=\frac{K_r(x,y)}{K_r(x',y)},\qquad
 \Gamma(x,x',z)=\tfrac12\log\!
 \left(\mathbb E[W\mid x,x',z]\,\mathbb E[1/W\mid x,x',z]\right)\ge0 .
$$
The conditional density of $y$ is proportional to $K_r(x,y)K_r(x',y)L_u(y,z)$. Thus integrating $e^\Gamma$ over $z$ given $x,x'$ gives $C(x,x')/K_{2r}(x,x')$. In particular $C$ dominates $K_{2r}$ pointwise with equality on the diagonal. This is an entrywise comparison only. Independence of the bridges given the endpoints gives
$$
 \Psi_M=\log\mathbb E_{2rM}\exp\!\left(\sum_{i=0}^{M-1}
            \Gamma(x_i,x_{i+1},z_i)\right)
        =\log\frac{\operatorname{Tr} C^M}{Z_{2rM}},
 \qquad
 \left|\frac{\Psi_M}{M}-G_{\rm op}\right|
       \le \frac{Y(2r)}{M}.                                       \tag{7}
$$
Indeed $\|C\|^M\le\operatorname{Tr} C^M\le\|C\|^{M-1}Z_{2r}$ by positivity and the trace identity, and $0\le Y(2rM)\le Y(2r)$. The ratio in (7) again cancels raw normalizations. Taking $M=\lfloor P/(2a)\rfloor$ in §3 yields $g_{\rm op}$ after division by $M P^3$ and the ordered limits. The auxiliary time period can differ from $s$.

## 5. A comparison with arbitrarily small positive spectral weights

The following transfer family tests the strength of (5). Given **any** function $b:\mathbb N\to[0,\infty)$ with $b(q)=o(q)$, one can simultaneously achieve
$$
 g_{\rm op}(q,1)\le C e^{-b(q)},\qquad
 \lim_{P\to\infty}P^{-3}\log Z_P(t)\sim c\,t^{-3}\quad(t\to\infty),
 \qquad 0<\lim_{P\to\infty}\log Z_P(P)<\infty,                      \tag{8}
$$
with a single bounded site reading whose limiting spectral measure charges every $(0,v)$, $v>0$. Here $Z_P(t)$ denotes a trace at **physical** period $t$ on spatial side $P$. The same ordinary traces at every period can also occur with the reading supported away from zero. This example has a strictly positive, symmetric, positive semidefinite time transfer and spatial translation symmetry. It has a global translation variable and volume-dependent local parameters. It has no asserted spatially local Wilson action, spatial reflection properties, spacetime cone or reconstructed four-dimensional field theory. It tests deductions using the time transfer and scalar trace data alone.

Take $\Lambda_P=(\mathbb Z/P\mathbb Z)^3$, $V=P^3$ and enumerate its sites by $j=1,\ldots,V$ in any order. Set $E_j=(j/V)^{1/3}$ and
$$
 d(E)=\exp\!\left[-\sup_{k\ge1}(b(k)-kE)_+\right],\quad 0<E\le1 .
$$
On every compact interval away from zero the supremum reduces to a finite maximum because $b(k)/k\to0$. Thus $0<d\le1$ and $d$ is continuous there. Select index $j$ if
$$
 \left\lfloor\sum_{i\le j}d(E_i)\right\rfloor
   -\left\lfloor\sum_{i<j}d(E_i)\right\rfloor=1.
$$
The selected and fractional counts on any index interval differ by less than one. By approximation by step functions and the small fraction of $E_j$ near zero, for every bounded test $f$ continuous away from zero,
$$
 V^{-1}\sum_{j\ {\rm selected}} f(E_j)
       \longrightarrow 3\int_0^1 E^2 d(E) f(E)\,dE.                \tag{9}
$$

Each site has values $0,+1,-1$. At activity $\alpha$ let
$\pi_\alpha=(1-\alpha,\alpha/2,\alpha/2)$, $h=\sqrt{\pi_\alpha}$ and use counting measure for the transfer
$$
 T_{E,\alpha}(t)=hh^\top+e^{-tE}(I-hh^\top).
$$
Set $\alpha=1/4$ on selected sites, $\alpha=e^{-P^2}$ elsewhere. Take the tensor product of all site transfers and a single register $g\in\Lambda_P$ with transfer $\Pi+e^{-t/\sqrt P}(I-\Pi)$, where $\Pi$ projects onto the uniform vector. These matrices are strictly positive entrywise for $t>0$, symmetric and positive definite. The time semigroup allows arbitrary integer subdivisions $D$ with tick $1/D$. All physical-cut calculations are independent of this subdivision.

Conjugate the whole semigroup by the bijection $(g,y)\mapsto(g,\xi)$, $\xi_x=y_{x+g}$, with $y$ the site array. Translation by $a$ on the new cut is $(g,\xi)\mapsto(g-a,\xi_{\bullet-a})$. It acts only on the uniform register in the old coordinates, so the transfer is translation invariant. The reading $F=\xi_0$ uses one site of the new array, without access to the register. The permutation of the entire array when the register moves is nonlocal dynamics.

Every choice of activities has the same traces
$$
 \log Z_P(t)=\log[1+(V-1)e^{-t/\sqrt P}]
             +\sum_{j=1}^V\log(1+2e^{-tE_j}).
$$
At fixed $t>0$ the limit per volume is $3\int_0^1 E^2\log(1+2e^{-tE})\,dE$. Substituting $w=tE$ proves the second assertion of (8) with $c=3\int_0^\infty w^2\log(1+2e^{-w})\,dw$. At $t=P$ the register term tends to zero and the sum increases to $\sum_{j\ge1}\log(1+2e^{-j^{1/3}})$, finite and positive.

At period $P$, the register coincides at times $0,t$ with probability
$$
 \frac{V a_t a_{P-t}}{1+(V-1)e^{-\sqrt P}},
 \qquad a_v=V^{-1}+(1-V^{-1})e^{-v/\sqrt P}.
$$
This tends to one for fixed $t$. Given coincidence the label is uniform. Distinct labels give zero correlation since the site arrays are independent with sign symmetry. In one label the correlation is
$$
 c_{E,\alpha,P}(t)=
 \frac{\alpha(e^{-tE}+e^{-(P-t)E})+2(1-\alpha)e^{-PE}}
      {1+2e^{-PE}} .
$$
Indeed insert $\operatorname{diag}(0,1,-1)$ twice in the two-factor time trace and expand the projectors. Uniformly for $E$ bounded away from zero the error from $\alpha e^{-tE}$ tends to zero. Hence (9) gives
$$
 \lim_{P\to\infty}\mathbb E_P F(0)F(t)
       =\frac34\int_0^1 E^2d(E)e^{-tE}\,dE .                      \tag{10}
$$
The same formula holds at zero time. This is an explicit positive Laplace measure with mass in every positive neighborhood of zero. Selecting instead only sites with $E_j\ge1/2$ gives the same time traces and a nonzero limiting measure for this reading supported in $[1/2,1]$.

## 6. What each affinity bound detects

In the comparison family, the kernel $B$ in (1) tensorizes, including the long-ring channel. Conjugation by the same bijection on the cut preserves all the norms, affinities and informations. Thus $G_{\rm op}$ adds over labels and the register. The register contributes at most $\log V$. At fixed $q$ a site with activity $e^{-P^2}$ has transfer within $O(e^{-P^2/2})$ entrywise of $\operatorname{diag}(1,e^{-tE},e^{-tE})$, uniformly in $t>0$. For the channel at physical lag $1$, $D_P(y)\ge e^{-PE}\ge e^{-P}$. Every off-diagonal transition is $O(e^{-P^2+P})$, and the diagonal follows by row sums. The corresponding $B$ therefore tends uniformly to $\operatorname{diag}(1,e^{-qE},e^{-qE})$ in entrywise difference, using $|\sqrt a-\sqrt b|\le\sqrt{|a-b|}$. Its log squared norm tends uniformly to zero. Taking an infinite-time stationary transition **before** this volume limit could change this conclusion.

On a selected site the operator gain is bounded by the log trace $\log(1+2e^{-2qE})\le 2e^{-2qE}$. Using (9) and $d(E)e^{-qE}\le e^{-b(q)}$ gives
$$
 0\le j(q)\le g_\mu(q,1)\le g_{\rm op}(q,1)
 \le 6\int_0^1 E^2 d(E)e^{-2qE}\,dE
 \le 2 e^{-b(q)}.                                                  \tag{11}
$$
Here the trace bound needed for (5) follows from the explicit formula above. This proves (8). In particular even arbitrary fixed subexponential targets for these upper bounds leave a gapless time spectrum possible in this comparison class.

There is also a separation of the two tests on the same ordinary traces. Replace the activities by $\alpha(E)=\tfrac14e^{-1/E}$ at **every** label, independently of $P$ at given energy. Formula (10) now has density $3E^2\alpha(E)$ by the same argument. For fixed $E>0$ the long-ring law tends to $\pi_\alpha$ and the channel tends to $a I+(1-a)\mathbf 1\pi_\alpha^\top$ with $a=e^{-E}$. Writing $r_0=e^{-qE}$ and $T=T_{E,\alpha}(q)$, the limiting kernel satisfies
$$
 B_E(x,z)^2=aT(x,z)^2+(1-a)\pi_\alpha(z)T_{E,\alpha}(2q)(x,x).
$$
These limits are uniform away from zero. The one-label $G_\mu$ lies between $-2\log3$ and $\log3$ by (2), and the register has the corresponding bounds with $\log V$. Thus the two gains per volume converge to the integrals of their one-label limits against $3E^2\,dE$.

Each $B_E(x,z)\le1$. In $\langle h,B_E h\rangle$ the $0,0$ term is at most one and the rest are $O(\sqrt{\alpha})$. The trace bound also applies. Thus the limiting fixed-reference gain at energy $E$ is at most
$C\min(e^{-1/(2E)},e^{-2qE})\le C e^{-\sqrt q}$.
On the other hand, the squared norm of the column $z=0$ is at least
$$
 1-C\alpha+2(1-a)(1-\alpha)r_0^2 .
$$
Indeed its $0,0$ square is at least $(1-\alpha)^2$ and both other terms contain the displayed reset contribution. For $1/q\le E\le 2/q$ and large $q$, this is at least $1+c_0/q$ with an absolute $c_0>0$. Integrating the log bound and using nonnegativity elsewhere proves
$$
 0\le g_\mu(q,1)\le C e^{-\sqrt q},
 \qquad g_{\rm op}(q,1)\ge c_1 q^{-4}.
$$
The optimization over product marginals can lose much of the gain from conditioning. Neither example establishes anything about the existence of such modes in the isotropic Wilson theory.

## 7. Finite checks

The [program](scripts/wilson_conditional_affinity.py) and [record](data/wilson_conditional_affinity.json) check the three-cut identity, the conditional variance, the clock comparison and the positive bridge integral on finite transfers. They also check the site and register formulas, the tensorization and permutation, deterministic label rounding and the two regimes of the site bounds. These checks do not test the Wilson exponential rate or the continuum assumptions.

