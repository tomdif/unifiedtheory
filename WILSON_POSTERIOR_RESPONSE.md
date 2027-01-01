# A positive Gaussian response for the ordinary Wilson ring

31 December 2026 (New York) · Conditional proof for review · [Interior comparison](WILSON_INTERIOR_CONTINUATION.md) · [Balanced weak step](WILSON_BALANCED_WEAK_STEP.md) · [Initial interval](WILSON_POSTERIOR_WINDOW.md) · [Parity example](WILSON_POSTERIOR_PARITY.md) · [Checks](scripts/check_wilson_posterior_response.py) · [Record](data/wilson_posterior_response.json)

## 1. What the response measures

Use the periodic $SU(2)$ box of the [interior comparison](WILSON_INTERIOR_CONTINUATION.md#1-the-pair-and-the-test) with time $N$, spatial periods $2N$, $4\mid N$, $S=(2N)^3$, all electric sectors and Wilson half-trace coefficient $b\asymp\log N$. Let $Q$ be the gauge-projected transfer in Perron units, $z(t)=\mathrm{Tr}\,Q^t$, $m=N/2$ and $\nu(dx)=v(x)^2dx=Q^N(x,x)\,dx/z(N)$ with probability Haar $dx$. Use the unit vector in $L^2(\nu)$
$$
 \Psi(x)=H(x,\cdot),\qquad
 H(x,y)=\frac{Q^m(x,y)}{\sqrt{z(N)}\,v(x)v(y)},\qquad
 J(x,y)=\langle\Psi(x),\Psi(y)\rangle
       =\frac{Q^N(x,y)}{z(N)v(x)v(y)} .
$$
These are the opposite-cut kernels on this same ring. All asymptotic constants may depend on a fixed physical reference.

Sample one ordinary time step with its temporal links under the full ring law $\Pi_*$. Transport the second spatial cut into the temporal frame of the first. Write $X,Y\in\mathbb R^{12S}$ for the two cuts, using unit quaternions for the $3S$ spatial links on each cut. Set
$$
 Z=X+Y,\qquad O_s=\sqrt{s}\,Z+G,\qquad
 r(s)=\mathbb E_*\left\|\operatorname{Cov}_*(\Psi(X),Z\mid O_s)\right\|_{\rm HS}^2
$$
with independent standard real Gaussian $G$ of dimension $12S$. The covariance has one Hilbert-valued column for each real coordinate of $Z$. Throughout this observation experiment the ring remains at $b$.

Assume $z(N/4)=O(1)$. We prove
$$
 \boxed{\displaystyle
 \int_0^b r(s)\,ds
    =1-\frac{\langle v,Q^N v\rangle_{dx}}{z(N)}-\epsilon_N,
        \qquad 0\le\epsilon_N\le C/N .}                              \tag{1}
$$
In fact the same statement with $\epsilon_N=o(1)$ holds with upper limit $b-y$ uniformly for $0\le y\le c b\sqrt{\log N/S}$ at any fixed $0<c<1/\sqrt3$. Equation (8a) gives a power bound there. These endpoint results require no signed source hypothesis. With the time-averaged plaquette susceptibility (10) below,
$$
                  r(0)=0,\qquad 0\le r'(0+)\le C/(N b^\gamma).       \tag{2}
$$
The derivative bound uses positivity of the ordinary transfer. Only the zero temporal frequency of the source covariance is needed.

Since $\langle v,Q^Nv\rangle\le1$, a mesh upper limit of $.09362$ on the integral through either endpoint suffices for eventual $z(N)-1\le .10330$. Indeed $.09362(1+.10330)<.10330$. This is the first allowance in the [trace test](WILSON_JOINT_SHIFT_MOMENTS.md#1-four-finite-implications). The upper bound on the integral is open. Equation (2) is a derivative at one endpoint, with no uniform remainder in the mesh.

**Updated numerical implication.** With the [coupled corner calculation](WILSON_COUPLED_CORNERS.md#1-result), a limsup of $.125224$ suffices for a positive finite rate. See [the later one-step calculation](WILSON_COMPACT_FRAME.md#5-a-numerical-target-for-one-ordinary-periodic-step) for the improved high-strength interval and the precise trace assumptions.

## 2. A fixed-prior identity

For any probability law on $(X,Y)$ with bounded $Z$, let $A$ be a real separable Hilbert-valued function of $(X,Y)$ of finite second moment. With the same independent observation define $M_s=\mathbb E[A\mid O_s]$. Then
$$
 \mathbb E\|M_u\|^2-\|\mathbb E A\|^2
    =\int_0^u\mathbb E\|\operatorname{Cov}(A,Z\mid O_s)\|_{\rm HS}^2\,ds .
                                                                    \tag{3}
$$
To see this, put $t=\sqrt{s}$ and for a possible observation $h$ set
$$
 L=\exp(t h\cdot Z-t^2\|Z\|^2/2),\qquad
 p=\mathbb E L,\qquad a=\mathbb E(AL),\qquad M=a/p .
$$
The observation density relative to standard Gaussian measure $d\eta(h)$ is $p$. Both $a$ and $p$ satisfy $t\partial_t f=-(\Delta_h-h\cdot\nabla_h)f$. Integrate the derivative of $\|a\|^2/p$ by Gaussian integration by parts. The second differential of $(a,p)\mapsto\|a\|^2/p$ on a direction $(u,w)$ is $2\|u-Mw\|^2/p$. Thus
$$
 t\partial_t\int p\|M\|^2d\eta
      =2\int p\|\nabla_h M\|_{\rm HS}^2 d\eta,\qquad
 \partial_{h_j}M=t\operatorname{Cov}(A,Z_j\mid O_s=h).
$$
This gives (3) after changing variables and taking the continuous limit at zero. At each fixed mesh, for bounded $t$ the likelihood and its inverse are bounded by $\exp(C(1+\|h\|))$. The derivatives used here and below are bounded by a polynomial times such an exponential, including after division by $p$. These bounds justify all differentiation and integration by parts. Finite Hilbert projections also give the identity by passage to the limit.

## 3. The common frame and the balanced version

At spatial edge $e$ the temporal plaquette half-trace is $W_e=X_e\cdot Y_e$ in the transported frame. In particular
$$
       \|Z\|^2=6S+2X\cdot Y,\qquad X\cdot Y=\sum_e W_e .
$$
The frame change multiplies each second-cut link at its ends by the corresponding temporal links and their inverses. For fixed temporal links this is a Haar-preserving gauge transformation of the second cut. The spatial weights and separately gauge-invariant endpoint functions are unchanged. Integrating the now redundant temporal variables gives the raw density $T_g(x,y)=a(x)a(y)e^{g x\cdot y}$ relative to slice Haar, including the ordinary normalization in $a$. Gauge averaging either endpoint recovers the projected step $B_g$, with $B_b=Q$.

For the balanced pair of the [interior note](WILSON_INTERIOR_CONTINUATION.md#1-the-pair-and-the-test), lift by the conditional temporal links at coupling $g$. Its common-frame density is $f_g(x)T_g(x,y)f_g(y)$. The multiplier is gauge invariant by the marginal equation for $B_g$. Integrating in $y$ against any gauge-invariant multiplier allows replacement of $T_g$ by $B_g$ by Haar averaging, so both marginals are still $\nu$. For a fixed $g\ge0$, observe this law at $s=g$. Multiplication by $L$ cancels $e^{g x\cdot y}$ and leaves identical factors in $x$ and $y$. Thus the two cuts are conditionally independent and identically distributed.

For any square-integrable gauge-invariant Hilbert feature $\Phi$, (3) gives
$$
 \mathbb E_{\pi_g}\langle\Phi(X),\Phi(Y)\rangle-\|\mathbb E_\nu\Phi\|^2
 =
 \int_0^g\mathbb E_{\Pi_g}
 \|\operatorname{Cov}_{\Pi_g}(\Phi(X),Z\mid O_s)\|_{\rm HS}^2\,ds .   \tag{4}
$$
Here $\pi_g$ is the projected pair and $\Pi_g$ the lift. For $\Phi=\Psi$ this measures the excess of $J$. For the $H$ feature take the vector of components $q_i^{m/2}h_i(x)/(z(N)^{1/4}v(x))$ in an orthonormal real eigenbasis of the positive spectrum of $Q$, with $Qh_i=q_i h_i$. Its Gram kernel is $H$ and its mean squared norm is $z(m)/\sqrt{z(N)}$. This gives exactly $F(g)$ from the interior note, including at fixed positive $g$. The prior in (4) stays at that same $g$ for every $s$ inside its integral.

Under the further assumptions of the [balanced weak step](WILSON_BALANCED_WEAK_STEP.md#1-a-weak-step-seen-by-full-slices), the integral (4) for the $H$ feature is uniformly $o(1)$ on its stated weak interval. That estimate concerns priors balanced at the weak coupling $g$. The prior in (1) is the ordinary ring at $b$, even for observations of strength $s$ within this same interval.

## 4. Recovering the bounded feature under the ordinary law

In the common frame the positive measure $R$ and the ordinary probability $\Pi_*$ have densities
$$
     v(x)T_b(x,y)v(y),\qquad T_b(x,y)Q^{N-1}(x,y)/z(N)
$$
respectively. The separately gauge-invariant return arc allows the same frame change as above. The [one-step bounds (4) and (6)](WILSON_INTERIOR_CONTINUATION.md#3-entropy-of-the-marked-pair-relative-to-a-one-step-measure) give
$$
 R(1)\le1,\qquad
 \int(1-J)\,dR\le C/N,\qquad D(\Pi_*\Vert R)\le C/N .               \tag{5}
$$
Here $D$ uses the displayed subprobability directly. Indeed the first two follow from $R(1)=\langle v,Qv\rangle$ and $\int J\,dR=z(N+1)/z(N)$. For the third bound apply the diagonal Cauchy–Schwarz inequality to $Q^{N-1}$ in the likelihood ratio, then Jensen under either marginal $\nu$ to get $\log(z(N-1)/z(N))$. The required trace differences are $O(1/N)$ by $q^{N-1}(1-q)\le C q^{N/4}/N$ on $[0,1]$.

Append $O_b$ to $R$ and denote the resulting measure by $\widehat R$. Let $m_R(h)$ be the posterior mean of $\Psi(X)$ under normalized $\widehat R$. The identical conditional factors in §3 apply again with multiplier $v$. Consequently the loss $U(x,h)=\|\Psi(x)-m_R(h)\|^2$ satisfies
$$
      0\le U\le4,\qquad \int U\,d\widehat R=\int (1-J)\,dR\le C/N .  \tag{6}
$$
Indeed the posterior squared mean is the posterior expectation of $J$. Appending the same observation to $\Pi_*$ preserves the relative entropy in (5). For any probability $P$ on the extended space and $\lambda>0$ the entropy inequality and the secant bound for $e^{\lambda U}$ give
$$
 \lambda\mathbb E_P U
 \le D(P\Vert\widehat R)+\log\int e^{\lambda U}d\widehat R
 \le D(P\Vert\widehat R)+C(e^{4\lambda}-1)/N .                      \tag{7}
$$
Use $\lambda=1$ on the extended ordinary law. Its own posterior mean minimizes squared error, giving $\epsilon_N=\mathbb E_*\|\Psi(X)-\mathbb E_*[\Psi(X)\mid O_b]\|^2\le C/N$. Now (3) and $\|\mathbb E_\nu\Psi\|^2=\langle v,Q^Nv\rangle/z(N)$ prove (1). This argument uses conditional independence under $\widehat R$ only.

For $s=b-y>0$ append the invertibly rescaled observation $\sqrt{b/s}\,O_s$ to $\Pi_*$. Its conditional mean given the pair is again $\sqrt b\,Z$, now with covariance $(b/s)I$. The relative entropy of this extended law $P$ is
$$
 D(P\Vert\widehat R)
 =D(\Pi_*\Vert R)+6S\left(b/s-1-\log(b/s)\right)
 \le C/N+C S(y/b)^2 \qquad (0\le y\le b/2).
$$
Apply (7) at $\lambda=(\log N)/4$ and optimize the predictor by using the true conditional mean. Thus the error replacing $\epsilon_N$ in (1) at this earlier endpoint is bounded by
$$
             C\frac{1+ S(y/b)^2}{\log N}.                          \tag{8}
$$
A sharper error follows by comparing the two noise levels under the **same** subprobability $R$. Write $\delta=y/b$. Let $\widehat R_s$ append the rescaled observation to $R$. For any fixed $p>1$ with $p\delta<1$, its density ratio $L_s$ with respect to $\widehat R$ satisfies
$$
 L_s=(1-\delta)^{6S}\exp\left(\tfrac12\delta\|h-\sqrt b\,Z\|^2\right),
 \qquad
 \int L_s^p\,d\widehat R
 = R(1)\left(\frac{(1-\delta)^p}{1-p\delta}\right)^{6S}.
$$
This is a conditional Gaussian integral. Relative to $\widehat R_s$ the entropy of $P$ is only $D(\Pi_*\Vert R)$. Use the entropy inequality at unit strength as in (7), now with $\widehat R_s$ in place of $\widehat R$. The risk of the old predictor bounds the optimal error at $s$. Since $U\le 4$, Hölder and (6) give
$$
 \epsilon_N(s) \le C/N+C\int U\,d\widehat R_s
 \le C/N + C_p N^{-(1-1/p)}
       \exp\left(\frac{6S}p[p\log(1-\delta)-\log(1-p\delta)]\right).
$$
For $0\le\delta\le c\sqrt{\log N/S}$ the exponent is at most $3(p-1)c^2\log N+o(1)$ by Taylor expansion. If $0<c<1/\sqrt3$, take $p=1/(\sqrt3 c)$ to obtain the uniform bound
$$
          \epsilon_N(s)\le C_c N^{-(1-\sqrt3 c)^2}.                \tag{8a}
$$
In particular the error is at most $N^{-1+o(1)}$ in the little-$o$ range by allowing every fixed small $c>0$. Finally, (5) with the entropy inequality at unit strength for $0\le1-J\le1$ gives $\mathbb E_*(1-J)=O(1/N)$, which we will use below.

## 5. The initial response and temporal susceptibility

The ordinary law in the common frame is invariant under simultaneous vertex gauge transformations. Given the two cuts, independent Haar transformations at all spatial vertices average $Z$ to zero. They also average a product of coordinates on distinct spatial edges to zero, since at least one vertex occurs exactly once. The spatial periods exclude double edges. On a single edge left multiplication by a Haar unit quaternion makes a fixed vector uniform on its sphere. With $\alpha,\beta$ denoting its four coordinates, the averaged product is
$$
    \overline{Z_{e,\alpha}Z_{e,\beta}}
          =\delta_{\alpha\beta}\|Z_e\|^2/4
          =\delta_{\alpha\beta}(1+W_e)/2 .
$$
Since $\Psi(X)$ is gauge invariant, $\mathbb E_*Z=0$ and $\operatorname{Cov}_*(\Psi(X),Z)=0$. This gives $r(0)=0$. Differentiating the normalized likelihood at $t=0$ as in §2, the derivative of the $j$th conditional covariance column is $\sum_k h_k\operatorname{Cov}_*(\Psi(X),Z_jZ_k)$. Divide the squared norm by $t^2$ and pass to the Gaussian integral by the derivative majorants in §2. Using the four equal diagonal terms on each edge gives
$$
 \boxed{\displaystyle
 r'(0+)=\sum_{j,k}\|\operatorname{Cov}_*(\Psi(X),Z_jZ_k)\|^2
       =\sum_e\|\operatorname{Cov}_*(\Psi(X),W_e)\|^2 .}             \tag{9}
$$

Write $V_{t,e}=W_{t,e}-\mathbb E_*W_{t,e}$ for the temporal plaquette at step $t$ and edge $e$. For the bound in (2) assume
$$
 \sup_{\|d\|_2=1}
 \operatorname{Var}_*\left(N^{-1/2}\sum_{t=0}^{N-1}\sum_e d_e V_{t,e}\right)
                          \le C b^{-\gamma}.                      \tag{10}
$$
This follows for $0\le\gamma\le2$ from the [signed source estimate (1)](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) on the ordinary test box alone. Use coefficients $\pm d_e/\sqrt N$ at all times, zero on all other plaquettes. Their scaled maximum is at most $b^{\gamma/2}/\sqrt N$, which vanishes. Each squared coefficient sum is one. The two exponential bounds imply a bounded second moment about the deterministic reference after scaling by $b^{\gamma/2}$. Subtracting the actual mean can only improve the variance estimate.

### Using positivity to retain the full factor of time

Use a real orthonormal eigenbasis of $Q$ in $L^2(dx)$, now including its kernel. For each edge let $M_e$ be the transfer with the real centered insertion $V_{0,e}$ before temporal integration. It is symmetric by time reflection and has a bounded kernel at any fixed mesh. Put $M_d=\sum_e d_e M_e$ and
$$
 K_{ij}=\sum_{a=0}^{N-2}q_i^a q_j^{N-2-a},\qquad q^0=1 .
$$
Expand the variance in (10) using time translation. The equal-step term is nonnegative. The remaining $N-1$ lags give
$$
 \frac1{z(N)}\sum_{a=0}^{N-2}\operatorname{Tr}(M_d Q^a M_d Q^{N-2-a})
  =\frac1{z(N)}\sum_{i,j} K_{ij} |(M_d)_{ij}|^2
  \le C b^{-\gamma}\|d\|_2^2 .                                    \tag{11}
$$
Centering ensures that these traces already give the covariances. All the spectral weights are nonnegative.

Set $D_{ij}=\int h_i(x)\Psi(x) h_j(x)\,dx$. Parseval gives $\sum_j\|D_{ij}\|^2=1$. The operator $C$ from spatial coefficients to the feature space with columns $\operatorname{Cov}_*(\Psi(X),W_e)$ has expansion
$$
           C d=\frac1{z(N)}\sum_{i,j} q_i^{N-1}D_{ij}(M_d)_{ji}.
$$
This is the trace with the feature at the first endpoint of the marked step. Factor it through square-summable arrays on $(i,j)$ with $K_{ij}>0$. The first factor $d\mapsto (\sqrt{K_{ij}/z(N)}(M_d)_{ji})$ has squared operator norm at most $C_0 b^{-\gamma}$ by (11). The second has Hilbert-valued columns $q_i^{N-1}D_{ij}/\sqrt{z(N)K_{ij}}$. Thus
$$
 \|C\|_{\rm HS}^2 \le
  \frac{C_0 b^{-\gamma}}{z(N)}
             \sum_{q_i>0,j}\frac{q_i^{2N-2}}{K_{ij}}\|D_{ij}\|^2 .   \tag{12}
$$
The estimate below proves convergence and justifies this factorization, or one can first take finite spectral truncations.

For $x=q_j/q_i\ge0$ the scalar factor is
$$
 \frac{q_i^{2N-2}}{K_{ij}}
       =\frac{q_i^N}{1+x+\cdots+x^{N-2}}
       \le q_i^N\left((1-x)_++\frac1{N-1}\right).
$$
For $x<1$ subtract $1-x$ and use $x^{N-1}/(1+\cdots+x^{N-2})\le 1/(N-1)$. For $x\ge1$ the sum is at least $N-1$. The signed sum has the exact expression
$$
 \frac1{z(N)}\sum_{i,j}q_i^{N-1}(q_i-q_j)\|D_{ij}\|^2
             =1-\mathbb E_*J(X,Y)=O(1/N) .                          \tag{13}
$$
Indeed the two terms come from Parseval and from inserting the feature at each end of one step. The sum of magnitudes of the negative terms is at most $z(N)/N$ before division. For $q_j>q_i$, use
$q_i^{N-1}(q_j-q_i)\le q_j^N/N$ by maximizing $u^{N-1}(1-u)$, then sum over $i$ by symmetry and Parseval. Thus the positive part of (13) is also $O(1/N)$. The term $1/(N-1)$ in the scalar bound for (12) costs only $z(N)/(N-1)$ in the sum. This proves (2) by (9).

The positivity argument applies to correlations in the ordinary unconditioned ring. At a positive observation strength the likelihood changes the marked step and the spatial cut weights. Equation (11) does not furnish a bound on the conditional covariance in (3) there.

## 6. Finite diagnostics

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_posterior_response.py | diff -u data/wilson_posterior_response.json -
~~~

The replay tests (3) by Gaussian and interval quadrature for two-state models. It checks endpoint factorization, risk transfer including the change of noise, and the zero-strength derivative for an even feature. A quaternion second-moment test checks the factor in (9). Finite symmetric transfers with several noncommuting insertions test (11)–(13), and the threshold slack is computed in rational arithmetic. These diagnostics check the finite formulas. They provide no numerical estimate for the Wilson response.
