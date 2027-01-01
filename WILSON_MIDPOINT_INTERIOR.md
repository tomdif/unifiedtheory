# Whole-slice covariance bounds for the Wilson midpoint

31 December 2026 (New York) · Conditional proof for review · [Covariance identity](WILSON_MIDPOINT_COVARIANCE.md) · [Endpoint entropy](WILSON_MIDPOINT_WINDOWS.md) · [Overlap test](WILSON_MIDPOINT_TRACE.md#6-a-test-from-two-independent-predictions) · [Checks](scripts/check_wilson_midpoint_interior.py) · [Record](data/wilson_midpoint_interior.json)

## 1. Results

Use the [ordinary open strip](WILSON_MIDPOINT_TRACE.md#1-statement) at $b\asymp\log N$, $8\mid N$, $k=2l+1=N/4-1\ge3$, $T=N-k$, spatial periods $2N$, $S=(2N)^3$ and all electric sectors. The end weight is $v=\sqrt{Q^T(\cdot,\cdot)_{\rm diag}/z(T)}$ in Perron units. Keep this prior at every observation strength. Use $A$ for the left end and $X,Y$ for the two middle cuts in their common temporal frame. Put
$$
 \begin{aligned}
 Z&=X+Y,\qquad O_s=\sqrt s\, Z+G,\qquad W_e=X_e\cdot Y_e,\\
 K&=\operatorname{Cov}(\mathbb E[Z\mid A,O_s]\mid O_s),\qquad
 C_A=\operatorname{Cov}(Z\mid A,O_s),\\
 \overline C&=\mathbb E[C_A\mid O_s],\qquad
 C_s=\operatorname{Cov}(Z\mid O_s)=K+\overline C,\\
 f(s)&=\mathbb E\operatorname{Tr}K,\qquad
 \mathcal A(J)=\int_J\sqrt{\mathbb E\operatorname{Tr}K^2}\,ds .
 \end{aligned}
$$
Here $G$ has $12S$ independent standard real Gaussian coordinates. The square on $K$ denotes a matrix square. The bound below applies to the **actual** overlap integral, including the square before averaging over observations.

1. For all $0\le s\le b$ and every fixed $D>0$, with $\kappa_*>0$ depending on $D$ and the comparison constants for $b\asymp\log N$,
$$
 f'(s)+\mathbb E\operatorname{Tr}K^2+
                  \kappa_* b^{-2} f(s)
       \le v_2(s)+O_D(N^{-D}),\qquad
 v_2(s)=\mathbb E\|C_A-\overline C\|_{\rm HS}^2.                    \tag{1}
$$
Section 2 gives a stronger directional version and a second comparison with a posterior at full strength.

2. Without a pressure or source bound, for $0<u\le1$,
$$
           \mathcal A([0,u])\le C S(u^2/b^2+u^4).                 \tag{2}
$$
In particular this vanishes at $u=o(b/\sqrt S)$.

3. Assume $z(N/8)=O(1)$ for the rest of the results. With the additional signed source hypothesis (9) on one temporal layer of the **time-$(k+1)$ ring**, for $0<u\le c_0/b$ we obtain
$$
 \boxed{\displaystyle
 \mathcal A([0,u])\le
 C (u\log N+\sqrt S\,u^2)
                     \left(\int_0^u f(s)\,ds\right)^{1/2}+O(N^{-9}).} \tag{3}
$$
Thus the integral is $o(1)$ at $u=o(S^{-1/4})$ since $\int_0^b f=2I(A;O_b)=O(1)$ by [the trace bound (2)](WILSON_MIDPOINT_TRACE.md#1-statement).

4. Use the finite anisotropic estimate [§7, (14)](WILSON_INTERIOR_CONTINUATION.md#7-stronger-endpoint-estimate-by-changing-the-spatial-half-weights), with its diagonal transfer and transverse difference inputs. No signed source hypothesis is required here. For $0<\delta\le 1/16$ and $J_\delta=[b(1-\delta),b]$ we obtain
$$
 \boxed{\displaystyle
  \mathcal A(J_\delta)^2
       \le C\big(\delta\sqrt{S\log N}+ S\delta^2\big)
                      \int_{J_\delta} f(s)\,ds + O(N^{-18}).}       \tag{4}
$$
Consequently $\mathcal A(J_\delta)=o(1)$ for $\delta=c\sqrt{\log N/S}$ at any fixed $0<c<1/\sqrt3$, by the power saving in [the upper-window entropy estimate](WILSON_MIDPOINT_WINDOWS.md#4-the-last-interval-recovers-a-normalized-kernel-row).

These estimates bound both omitted pieces in the shortened test. A bound on $\mathcal A$ at the required allowance through the intervening strengths is still missing.

## 2. Coercivity from the actual Wilson conditional laws

Condition on $A,O_s=h$ and on all the links except a class of spatial links of $X$ not occurring together on any plaquette. The interior of the strip includes the middle step since $l\ge1$. Work in the common frame by transporting the upper slice and changing the next temporal links accordingly. This sets the middle temporal links to identity, preserves Haar measures on the other variables and leaves the gauge-invariant end weights unchanged. The observation factor is a product over slots. Its contribution in the spatial link $X_e$ is a linear field $\sqrt s\,h_e-sY_e$. Thus the conditional laws within the chosen class are independent with densities on the unit sphere proportional to
$$
           \exp(r_e\cdot X_e),\qquad |r_e|\le 6b+\sqrt s\,|h_e|.
$$
Indeed the outgoing temporal staple has coefficient $b-s$, the other five staples have coefficient $b$. Color the spatial slots by their three orientations and by parity of the sum of the two transverse coordinates. The resulting six classes have the required disjointness, including across the periodic seams.

For the single spin with $R=|r|$, the covariance is bounded below in quadratic form by
$$
       c(1+R)^{-2} I_4+c(1+R)^{-1}(I_4-\hat r\hat r^\top).          \tag{5}
$$
At zero choose any unit direction. To verify this, $t=1-\hat r\cdot X$ has density proportional to $[t(2-t)]^{1/2}e^{-Rt}$ on $[0,2]$. The normalizer is at most $C(1+R)^{-3/2}$. Both intervals $[1/4,1/2]/(1+R)$ and $[1,3/2]/(1+R)$ have probability bounded below. They give $\operatorname{Var}t\ge c(1+R)^{-2}$ and the transverse variance $\mathbb E[t(2-t)]/3\ge c(1+R)^{-1}$. Decrease $c$ to obtain (5).

Total covariance applied separately to each class, then averaging the six bounds, gives the full matrix inequality
$$
 \overline C(h)\succeq c\bigoplus_e
   \left\{\frac{I_4}{L_e^2}
       +\frac{\mathbb E[I_4-\hat r_e\hat r_e^\top\mid h]}{L_e}\right\},
       \qquad L_e=1+6b+\sqrt s\,|h_e|.                             \tag{6}
$$
All other variables in $Z$ are fixed when obtaining the bound for a class. There is no factor depending on $S$ in the average. Since $|Z_e|\le2$, the event $\max_e|h_e|>C_D\sqrt{\log N}$ has probability at most $N^{-D-5}$ with sufficiently large $C_D$, uniformly in strength. Use $\operatorname{Tr}K\le12S$ and on the good event $L_e\le C_D' b$. Now the [covariance identity (1)](WILSON_MIDPOINT_COVARIANCE.md#1-a-source-for-the-overlap) gives (1). In particular (6) retains a term of order $1/b$ on the transverse projections, without assuming that these dominate the prediction.

There is a different exact comparison. Couple $O_s$ by degradation of $O_b$ as in the window proof, and put
$$
 R_h=\operatorname{Cov}(\mathbb E[X\mid O_b]\mid O_s=h).
$$
By cancellation at $b$ the two cuts are conditionally iid there. Therefore $R_h=\operatorname{Cov}(X,Y\mid h)$ is symmetric positive semidefinite. In the common marginal law of $X,Y$ at $h$, let $P$ send a function of $Y$ to its conditional mean given $X$. It is a positive self-adjoint contraction, by this mixture of iid pairs. For any direction take $g(X)$ to be the centered scalar coordinate of $X$ in that direction. The end $A$ carries no additional information about $Y$ given $(X,h)$ by the strip factorization. Thus the quadratic form of $K$ is at most $\|(1+P)g\|^2$. The form of $C_s$ is $2\langle g,(1+P)g\rangle$. Since $P^2\le P$,
$$
     \overline C(h)\succeq K(h)-4R_h,\qquad
     4\mathbb E\operatorname{Tr} R_h
                 =\int_s^b\mathbb E\operatorname{Tr} C_t^2\,dt .    \tag{7}
$$
The second equality uses $\mathbb E[Z\mid O_b]=2\mathbb E[X\mid O_b]$, total variance and the Gaussian derivative identity for $Z$. In particular at $b$ the two losses in the covariance identity sum to at least $3\mathbb E\operatorname{Tr} K^2$. The correction $R_h$ is essential at smaller strengths.

## 3. Haar rotations near zero

The strip is invariant under simultaneous vertex gauges of the two middle cuts with the left end fixed. Insert fresh Haar gauges on all the vertices at graph distance at most one from either endpoint of a given spatial edge $e$. The distribution of $(A,Z)$ is unchanged. For fixed original field and $h$ the conditional weight of the gauges after observing the rotated field is proportional to
$$
              \exp\left(t\sum_{f\in J_e} h_f\cdot Z_f^g\right),
                      \qquad t=\sqrt s .
$$
Here $J_e$ contains all slots meeting the rotated vertices. The omitted squared norm is gauge invariant. The cardinality of $J_e$ and the multiplicity of this family are bounded by absolute constants. Write $m_e$ for the tilted mean of $Z_e^g$.

The constant term of $m_e$ is zero. The linear term is $t|Z_e|^2 h_e/4$ by left multiplication and the unpaired vertex signs. The quadratic term vanishes as well. In a term containing $e,f,f'$ the endpoints of $e$ have to have even total degree. Apart from a repeat of $e$ this forces $f,f'$ to meet the two different endpoints. All three edges then have both ends in the rotated set. Three edges with multiplicity cannot have even degree everywhere on this bipartite graph. In the repeated case $e,e,f'$ the last edge has at least one rotated endpoint and leaves odd degree. The normalizing denominator has zero linear coefficient because each edge in $J_e$ touches at least one rotated vertex. Real derivatives of order three of the normalized tilted mean are bounded by $C(\sum_{J_e}|h_f|)^3$, by differentiating expectations of bounded variables under the probability tilt. It follows that
$$
        |m_e-\sqrt s\,h_e|\le
         \tfrac12\sqrt s\,(1-W_e)|h_e|
               + C s^{3/2}\left(\sum_{f\in J_e}|h_f|\right)^3 .   \tag{8}
$$

For clarity one may insert gauges on **all** spatial vertices at once. For each coordinate condition first on the gauges outside its chosen set. The same expansion and remainder hold uniformly in those fixed rotations. Averaging gives (8) for the full posterior gauge mean simultaneously in every coordinate, given the original field and $h$. Its conditional average given $A,h$ is the desired predictor.

The single-edge chord $X_e-Y_e$ has every fixed $p$-norm $O_p(b^{-1/2})$ under the strip law. Indeed the middle-cut density is proportional to $a(x)a(y)\exp(-b|x-y|^2/2)$ with identical finite positive end factors after integrating the two outer arcs. Shifting the chord by any vector $v'$ decreases the integrated Gaussian kernel, by its Fourier representation as a nonnegative weight times a squared modulus times a cosine. Consequently $\mathbb E e^{u\cdot(X-Y)}\le e^{|u|^2/(2b)}$ for all $u$. In particular $1-W_e=|X_e-Y_e|^2/2$ has fourth norm $O(b^{-1})$.

Bound $\operatorname{Tr}K$ by the conditional squared prediction error about $\sqrt s\,h$, and use Jensen on the posterior gauge mean. Each $h_e$ has bounded moments of every fixed order for $s\le1$, also conditional on the field. By (8) and the triangle inequality in $L^2$,
$$
  \sqrt{\mathbb E\operatorname{Tr}K^2}
        \le\|\operatorname{Tr} K\|_{L^2}
        \le CS(s/b^2+s^3).
$$
Integration proves (2).

## 4. A larger initial interval with one-layer signed sources

For (3) assume on the periodic ring of time $k+1$ at the same $b$ and spatial sizes, on a single temporal layer, for some deterministic $w\in[-1,1]$,
$$
     \log\mathbb E_{k+1}\exp\left(\sum_e a_e(W_e-w)\right)
              \le C+C\sum_e a_e^2,\qquad \max_e|a_e|\le c .        \tag{9}
$$
This is additional to the short pressure bound. It concerns the shorter geometry. Boundedness allows removal of the maximum restriction after increasing $C$, by first bounding terms with $|a_e|>c$ by $2a_e^2/c$.

The same estimate holds on the open strip. Let $B_a$ be the ordinary step with the exponential inserted before gauge projection. It is symmetric by time reversal. For nonnegative integers $r+r'=l$, Cauchy–Schwarz gives
$$
 \begin{aligned}
 \mathbb E_{\rm strip} e^{\sum_e a_e(W_e-w)}
 &\le M^{-1}\|Q^r B_a Q^{r'}\|_{\rm HS}\\
 &\le M^{-1}\left[z(k+1)\mathbb E_{k+1} e^{2\sum_e a_e(W_e-w)}\right]^{1/2}.
 \end{aligned}
$$
Here $M=\langle v,Q^k v\rangle\ge z(N)/z(T)$, and the remaining powers at the ends are contractions. The squared Hilbert–Schmidt norm inserts two marks with intervening arcs of lengths $2r,2r'$ on the ring of time $2l+2=k+1$. Cauchy–Schwarz there gives the last inequality.

### Controlling the cost of selecting a direction after observing

Let $\pi$ be the strip field law before inserting all the extra vertex gauges of §3. Let $\pi_h$ be its posterior after the noisy observation with those gauges integrated out. Write $H_h=D_{\rm KL}(\pi_h\Vert\pi)$. For **every** output-dependent unit vector $d$ of spatial coefficients, the signed source bound and the entropy inequality give
$$
       \mathbb E_{\pi_h}\left(\sum_e d_e(W_e-w)\right)^2
                               \le C(1+H_h).                      \tag{10}
$$
Indeed the prior has a uniformly bounded moment of the exponential of a small constant times this square, by integrating the unrestricted linear bound against a scalar Gaussian. Apply the entropy inequality for each $h$.

We show for all $0\le s\le c_0/b$,
$$
      \Pr\{H_{O_s}>C_D(\log N+S s^2/b)\}\le N^{-D}.                \tag{11}
$$
Use comparison noise $D_s=\mathcal N(0,(1+s)I_{12S})$ and write $L_z(h)$ for the output density relative to $D_s$ at fixed $z=Z$ after gauge averaging. Gaussian integration on two independent frame copies and invariance of Haar give
$$
 \int L_z^2\,dD_s
 =\frac{(1+s)^{12S}}{(1+2s)^{6S}}
     \exp\left(-\frac{s^2|z|^2}{1+2s}\right)
     \mathbb E_g\exp\left(\frac{s(1+s)}{1+2s}\,z\cdot z^g\right).
$$
The log of the last expectation at scalar coefficient $\lambda$ is
$\lambda^2\sum_e|z_e|^4/8+O(S|\lambda|^3)$ uniformly for sufficiently small $|\lambda|$. The zero mean and variance $\sum_e|z_e|^4/4$ follow by the same Haar averages as above. For the remainder use the [finite product proof in §4](WILSON_POSTERIOR_WINDOW.md#4-a-uniform-logarithmic-expansion) on vertex Haar variables only. Each interaction uses two vertex variables, has magnitude at most $4|\lambda|$, and each vertex belongs to six interactions. Thus on a small fixed complex disk the sum of the norms of the exponential decrements at each variable is sufficiently small for the deletion-ratio induction there. The analytic log is bounded by $C S$ and Cauchy's estimate applies from degree three. In particular the radius is independent of $N$.

Expanding the scalar factors as well proves
$$
       \log\int L_z^2dD_s
         \le \tfrac{s^2}8\sum_e(|z_e|^2-4)^2+C S s^3
         \le C s^2 |X-Y|^2+C S s^3 .
$$
For the last bound use $|z_e|^2-4=-|X_e-Y_e|^2$ and $|X_e-Y_e|\le2$. Integrating the chord moment bound of §3 against independent Gaussian coefficients yields
$\mathbb E_\pi e^{C s^2 |X-Y|^2}\le (1-2C s^2/b)^{-6S}$ for small $s$. Therefore for $J(h)=\mathbb E_\pi L_Z(h)^2$, $p(h)=\mathbb E_\pi L_Z(h)$,
$$
       \int J\,dD_s\le e^{C S s^2/b},\qquad
       p^2\le J,\qquad H_h\le\log J(h)-2\log p(h).
$$
The last inequality is Jensen under the posterior. Under the true output density $p$, the events $J>e^t$ and $p<e^{-t}$ cost at most $e^{-t/2}\int J\,dD_s$ and $e^{-t}$ respectively. This proves (11).

### Bounding the largest eigenvalue

For any output-dependent unit direction $u=(u_e)_e$ in $\mathbb R^{12S}$, subtract the predictor $\sqrt{s}(1+w)h/2$ before bounding its conditional variance. By the expansion (8) with its explicit linear term, Jensen and (10),
$$
   u^\top K(h)u
     \le C s\max_e |h_e|^2(1+H_h)+C s^3\sum_e|h_e|^6 .             \tag{12}
$$
Indeed the linear residual is $\sqrt{s}\sum_e(u_e\cdot h_e)(W_e-w)/2$ and the sum of squared coefficients without $\sqrt s/2$ is at most $\max_e|h_e|^2$. The squared norm of the remainder uses bounded multiplicity of $J_e$. No union over directions is needed.

Except on an event of probability $O_D(N^{-D})$ at each strength, $\max_e|h_e|^2\le C_D\log N$ and $\sum_e|h_e|^6\le C_D S$. For the sum use $|h_e|\le2+|G_e|$ and any sufficiently large fixed even moment of the centered sum of independent $|G_e|^6$. Its moment of order $2p$ is $O_p(S^p)$ since each index must occur at least twice. Combining (11)–(12) and $b\asymp\log N$ gives the high probability bound
$$
       \|K\|_{\rm op}\le C_D(s\log^2 N+S s^3).
$$
Use $\operatorname{Tr}K^2\le\|K\|_{\rm op}\operatorname{Tr}K$ there and the deterministic $\operatorname{Tr}K\le12S$ elsewhere. Taking $D$ sufficiently large, integrating the square root and using Cauchy–Schwarz in $s$ proves (3).

## 5. Two posterior samples near full strength

At the upper end the relevant scale is the covariance of the full input conditioned on its observation. For all $s=b(1-\delta)$, $0\le\delta\le1/16$, we claim
$$
  \Pr\left\{\|C_s\|_{\rm HS}>
               C_D\frac{\sqrt{S\log N}+S\delta}{b}\right\}\le N^{-D}.
                                                                    \tag{13}
$$
This controls the Hilbert–Schmidt norm, which bounds the largest eigenvalue. The proof uses an additive subtraction on each endpoint before comparing two posterior draws.

Put
$$
       U=X\cdot Y-\tfrac12(B(X)+B(Y)),
$$
where $B$ is the sum of spatial plaquette half-traces on a cut. Let $L_t$ insert $e^{tU}$ in the central step. By the [finite anisotropic operator estimate (14)](WILSON_INTERIOR_CONTINUATION.md#7-stronger-endpoint-estimate-by-changing-the-spatial-half-weights), for $|t|\le c b$,
$$
      \mathbb E_{\rm strip}e^{tU}
          =M^{-1}\langle Q^l v,L_t Q^l v\rangle
          \le C e^{CS t^2/b^2}.
$$
The transfer comparison is on spatial periods $2N$ with the original normalization, and does not require that this strip have time period $N$. Chernoff at both signs gives a tail bounded by $C\exp[-c\min(b^2 u^2/S,bu)]$ at $|U|>u$. Integrating the tail gives
$$
          \|U\|_{L^p}\le C(\sqrt{Sp}+p)/b\qquad(p\ge2).            \tag{14}
$$

Let $\mathcal R$ be the joint law of $(X,Y,h)$ at $h=O_b$, and $\mathcal P$ its counterpart at $h=\sqrt{b/s}\,O_s$. Under $\mathcal R$ the vectors $X,Y$ are conditionally iid at fixed $h$. Write $\mu(h)=\mathbb E_{\mathcal R}[X\mid h]$. Double centering $U$ in this conditional product law gives the identity
$$
 U-\mathbb E_{\mathcal R}[U\mid X,h]-\mathbb E_{\mathcal R}[U\mid Y,h]
                      +\mathbb E_{\mathcal R}[U\mid h]
        = (X-\mu(h))\cdot(Y-\mu(h)).
$$
Conditional expectation contracts $L^p$, so (14) bounds the $p$-norm of the right side by $4C(\sqrt{Sp}+p)/b$. This is the reason for using the compensating spatial term in $U$. The same scalar product with *any two different* members of four conditionally iid cuts has that bound.

Let $\mathcal R^{[2]},\mathcal P^{[2]}$ be the laws obtained by drawing $h$ once from the corresponding marginal, then drawing two independent posterior pairs at that $h$. Let $Z_1,Z_2$ be their respective sums. Expanding into four scalar products gives
$$
 \|(Z_1-2\mu(h))\cdot(Z_2-2\mu(h))\|_{L^p(\mathcal R^{[2]})}
                       \le C(\sqrt{Sp}+p)/b.                      \tag{15}
$$
To change measure write $L=d\mathcal P/d\mathcal R$ and $\ell(h)=\mathbb E_{\mathcal R}[L\mid h]$. Explicitly
$$
   L=(1-\delta)^{6S}\exp(\delta |h-\sqrt b\,Z|^2/2),\qquad
   \frac{d\mathcal P^{[2]}}{d\mathcal R^{[2]}}=\frac{L_1 L_2}{\ell(h)} .
$$
The denominator appears only once because the two draws share the output. At $p=8,-4$,
$$
  \mathbb E_{\mathcal R}L^p
       =\big((1-\delta)^p/(1-p\delta)\big)^{6S}
       \le e^{C S\delta^2}.
$$
Conditional independence, Cauchy–Schwarz in $h$ and Jensen then imply
$$
 \mathbb E_{\mathcal R^{[2]}}\left(\frac{L_1L_2}{\ell(h)}\right)^2
    =\mathbb E_{\mathcal R}\frac{\mathbb E_{\mathcal R}[L^2\mid h]^2}{\ell(h)^2}
    \le\big(\mathbb E_{\mathcal R}L^8\big)^{1/2}
       \big(\mathbb E_{\mathcal R}L^{-4}\big)^{1/2}
    \le e^{C S\delta^2}.                                           \tag{16}
$$
For fixed $h$ the second moment matrix about $2\mu(h)$ under $\mathcal P$ is $C_s$ plus a positive rank-at-most-one correction, using the rescaled observation coordinates. Its squared Hilbert–Schmidt norm equals the conditional second moment of the scalar product in (15) under $\mathcal P^{[2]}$. Hence by Jensen, (15), (16) and Cauchy–Schwarz, for $p\ge2$,
$$
 \left(\mathbb E\|C_s\|_{\rm HS}^p\right)^{1/p}
     \le e^{C S\delta^2/p}\, C(\sqrt{Sp}+p)/b .
$$
Choose $p$ of order $\log N+S\delta^2$ and use Markov at a sufficiently large multiple of the bound. This proves (13).

Finally $\|K\|_{\rm op}\le\|C_s\|_{\rm HS}$ by total covariance. Apply the same trace estimate and exceptional-event bound as in §4, then Cauchy–Schwarz on $J_\delta$ of length $b\delta$. This gives (4). In particular if $\delta=c\sqrt{\log N/S}$, (4) costs only a factor $C_c\log N$ on the integrated first moment, which is polynomially small there. This use of the covariance estimate does not require the stronger input (9).

## 6. Finite diagnostics

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_midpoint_interior.py | diff -u data/wilson_midpoint_interior.json -
~~~

The checks use finite quaternion frame averages, one-spin quadrature, small positive strip transfers and Gaussian observation quadrature for the posterior matrix comparisons, conditional product centering, and shared-output likelihood ratio. These test identities and inequalities at finite size. They supply no Wilson interior allowance.
