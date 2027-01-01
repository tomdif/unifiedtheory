# The normalized radial pin changes the one-loop stiffness by a bounded endpoint determinant

26 December 2026 · Proof for review · [Integer verifier](scripts/wilson_radial_determinant.py) · [Enclosures](data/wilson_radial_determinant.json) · [Lean scalar checks](UnifiedTheory/Audit/WilsonRadialDeterminant.lean)

## 1. Result and conventions

This treats the radial variation of the time-plane rule in [Route D, Hunt 4L](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4L_BALABAN_1STEP_AF_AND_POLYMER_CONTRACTION.md). I keep the intermediate observations, including their **normalizing functions**, in the calculation. There is an exact cancellation at a stationary, perfectly aligned history. It works at any finite depth. It separates a bounded anisotropic term from any term growing linearly in the number of steps.

Use the [79 ordered paths](WILSON_SPATIAL_POLE.md#1-rule-and-result). An offset has three independent spatial coordinates with probabilities $1/4,1/2,1/4$ at $-1,0,1$. Given the offset, use a uniform order of the nonzero steps. The path for output direction $\rho$ follows the steps, takes two positive $\rho$ links and returns by the translated reverse steps. Use the **same** law for every direction, including parallel offsets. Write $M$ for the mean quaternion, $t=|M|\le1$ and $B=M/t$ when $t>0$.

Take the fine Wilson price $\sum_p(1-\mathrm{Re}\,U_p)$, once per unoriented face, using the scalar part of a unit quaternion. The action coefficient is $b$. Observe independent links at each new level with probability density relative to probability Haar
$$
 p_c(V\mid U)=\frac{\exp(bm\,V\cdot B)}{\mathcal I(bm)},\qquad
 m=\kappa_\rho r_c(t),\quad
 r_c(t)=\frac{t}{\sqrt{c+(1-c)t^2}},\quad
 \mathcal I(x)=\int_{S^3}e^{x v_0}\,dv .
 \tag{1}
$$
Here $\kappa_0=16/3,\ \kappa_{1,2,3}=12$. The interval $0\le c\le1$ runs from the polar rule to the linear mean. At $c=0$ take $r=1$ and use the straight double for $B$ if needed at a zero. At $c>0$, $mB$ extends by zero. The unit-flat normalization of REGPOLAR with parameter $\eta$ corresponds to $c=\eta^2/(1+\eta^2)$, thus $c=1/401$ at $\eta=0.05$.

Use $J\ge1$ successive dyadic steps ending on an $L^4$ torus. Prescribe a uniform commuting flux $\Theta=2\pi/L^2$ in one plane on the final torus. At its aligned history let $\Delta_{J,L}(c)$ denote the difference from $c=0$ of the order-$b^0$ stationary negative log density including the Hessian determinant. The difference at trivial field is zero. Here and below $b\to\infty$ at fixed depth is the one-loop convention. The calculation in this note only needs the **local** stationary expansion.

**Theorem.** For a time-space or a space-space plane, respectively, the following limits and enclosures hold:
$$
 \lim_{L\to\infty}\frac{\Delta_{J,L}(c)}{L^4\Theta^2}
    = c\,C_J^{\rm plane},\qquad
 |C_J^{\rm plane}-C_\infty^{\rm plane}|\le1.4\,2^{-J}.
 \tag{2}
$$

| Depth | $C^{\rm time\text{-}space}$ | $C^{\rm space\text{-}space}$ |
|---|---:|---:|
| 1 | $[0.0603289,0.0669679]$ | $[0.0805237,0.0899344]$ |
| Every $J\ge2$ and limit | $[0.0560041,0.0670289]$ | $[0.0678690,0.1019137]$ |

In particular the spatial minus temporal difference is at least $0.0008401c$ at every depth. Divide by the Wilson price $1-\cos\Theta$ instead of $\Theta^2$ to double all coefficients. This is the **change due to the radial rule**, relative to polar with identical paths and identical flat precision. It does not determine the polar part, the total anisotropy, the running coupling of a general action, or a physical mass. In particular adding $J$ copies of the one-step radial shift would give an incorrect slope.

## 2. The cancellation for a general aligned history

Use levels $0,\ldots,J$. Keep the last field fixed. Work in orthonormal link tangent frames. Eliminate the simultaneous gauge transformations that are identity at final sites by fixing a tree on each two-by-two-by-two-by-two cell at each integrated level, proceeding from coarse to fine. This leaves independent Haar measure on the free links, as in [the joint calculation](WILSON_SYM27_INTEGRAL.md#2-one-gauge-and-one-comparison-for-the-entire-stack). The tree choice and the tangent volume factors are common to both integrals.

The classical pin price is $m(1-V\cdot B)$. At $V=B$ it and its differential vanish. The Wilson input is assumed stationary and the means are nonzero. Let $Q_i=dB_i$ at this history, including the frame changes. For link variations $x_i$ put
$$
 (Dx)_i=x_i-Q_i x_{i-1},\qquad x_J=0,\qquad S=\kappa^{1/2}D .
$$
Use $r$ for the diagonal matrix of radial factors, tripled over colors. In tree coordinates the joint Hessian on integrated variables is
$$
 H_c=H_0-S^*(I-r)S .
$$
Indeed the only differentiated factors needed in a pin Hessian are the first derivatives of $V-B$ in $m|V-B|^2/2$. Assume both Hessians on the slice positive. No positivity assumption on the unconstrained Wilson Hessian is needed.

The elementary endpoint integral
$$
 e^{-x}\mathcal I(x)=\frac2\pi\int_0^2 e^{-x u}\sqrt{u(2-u)}\,du
        =\sqrt{2/\pi}\,x^{-3/2}(1+O(x^{-1}))
$$
follows by a Taylor expansion of $\sqrt{2-u}$ at zero and a tail estimate. Relative to $c=0$, the normalizers contribute $-\tfrac12\operatorname{Tr}\log r$ at order one. Thus the exact stationary difference is
$$
 \begin{aligned}
 \Delta
 &=\tfrac12\log(\det H_c/\det H_0)-\tfrac12\operatorname{Tr}\log r\\
 &=\tfrac12\log\det\big(I+(r^{-1}-I)R\big),\qquad
 R=I-S H_0^{-1}S^* .
 \end{aligned}                                                     \tag{3}
$$
Use the rectangular determinant identity, then factor $r$ on the left. All log determinants here are real logs of positive determinants.

Let $K_J$ be the Hessian in the **final links** of the stationary polar classical price, i.e. the Schur complement of $H_0$ in the full quadratic form with $x_J$ free. Set
$$
 Pz=\sum_{i=1}^J Q_J\cdots Q_{i+1}\kappa_i^{-1/2}z_i .
$$
There is a further identity
$$
 \boxed{\quad R=P^* K_J P,\qquad
   \Delta=\tfrac12\log\det_{\rm final}\big(I+K_J P(r^{-1}-I)P^*\big).\quad} \tag{4}
$$
To prove the first equality, write $z^*Rz$ as the minimum over integrated variations of the Wilson input quadratic form plus $\|Sx-z\|^2$. One may use all variables before tree fixing. The internal gauge directions annihilate $D$ by equivariance and annihilate the Wilson Hessian by stationarity and gauge invariance. Start with $a_0=0$, solve $a_i=Q_i a_{i-1}+\kappa_i^{-1/2}z_i$ and change variables to $x_i-a_i$. The input is unchanged and the final value has become $-Pz$. This gives the stated minimum. The second equality follows by the rectangular identity again. The matrix dimension on the right is $12L^4$, independent of the number of integrated layers.

The same proof works for other aligned equivariant observations with the indicated quadratic residuals. In (3) dropping the Hessian change or dropping the normalizers destroys the cancellation.

## 3. A flux on a growing torus

For a plane $(\mu,\nu)$ take uniform flux in a fixed circle of $SU(2)$. For example on a side $n$ use the $\nu$ link $e^{2\pi i x_\mu/n^2}$ and the $\mu$ link $e^{-2\pi i x_\nu/n}$ only at $x_\mu=n-1$, all other links identity. Straight doubling gives precisely the corresponding field on side $n/2$. The fine angle at input to pin $i$ is
$$
         \theta_i=\Theta/4^{h+1},\qquad h=J-i .
$$
In an affected direction the extra path phase is $\pm2\theta_i$ times the offset in the other direction, including at the seam by the plaquette identity. The affected set $\mathcal B$ is the time direction for a time-space plane and both directions of a space-space plane. The weighted phase average is $\cos^2\theta_i$ there and 1 elsewhere. Hence $B$ is the straight double, all pins align, and
$$
  (r^{-1}-I)_{i,\rho}
    =\mathbf 1_{\rho\in\mathcal B}
        \left(c\,\Theta^2\,16^{-(h+1)}+O(\Theta^4\,16^{-2(h+1)})\right).
                                                                    \tag{5}
$$
The Wilson first variation vanishes because the opposite staples balance, including noncommuting variations. This proves full stationarity.

For clarity, at fixed $J$ the integrated Hessians in (3) are uniformly positive in $L$ for all sufficiently large $L$. Here are details of the local limit used below.

* With zero background and in the common tree slice the quadratic form is the sum of the squared fine curl and the squared weighted residuals. In each Bloch fiber over final translations its kernel is zero. A curl-free fine field is a gradient plus a possible constant at zero momentum, by the elementary Fourier symbol of curl. Each $Q_i$ maps gradients to retained gradients and constants to doubled constants. Vanishing of the final variation kills the constant and forces the scalar gradient potential to be constant on final sites, where it can be set to zero. The remaining field is internal gauge, which has trivial intersection with the tree slice. Compactness of the fiber torus gives a common lower bound at fixed $J$.
* On any fixed box in final units the flux field has a simultaneous gauge with links tending uniformly to identity. Use a local tree and the elementary plaquette fillings, taking the retained restrictions for straight doubles. The tree slice for variations can be specified by zero variations of tree links, without requiring the underlying links to be identity. Conjugating the background therefore acts by orthogonal changes of tangent frames, preserving this slice. Local matrix entries approach the flat entries in these frames. To obtain the lower bound, cut a test vector into overlapping boxes with translates of a normalized cutoff whose squares sum to one. The finite-range quadratic-form error is bounded by a fixed row norm times the maximum squared variation of this partition across the range, tending to zero as box size grows. Even normalized indicators suffice, with error $O_J(1/\text{side})$. Choose the box first and then $L$.
* The upper bounds and ranges at fixed $J$ follow directly from the path list. Inverses of the joint matrices are approximated in operator norm uniformly in $L$ by finite polynomials, e.g. the geometric series after scaling by an upper spectral bound. Thus traces per final cell of products of the local matrices, direction masks and these inverses converge to flat infinite-volume traces. For a fixed polynomial each diagonal block is tested on a fixed box, in orthogonal local frames as above. The norm approximation bounds the remaining trace per cell. In particular this argument applies to the Schur complement and $P$ in (4). No global flat gauge for the flux field is being used.

By (5) the operator inside the log in (4) differs from identity by $O_J(\Theta^2)$ in norm. All terms beyond its linear trace cost $O_J(L^4\Theta^4)$. This establishes the reduction to the flat traces, with the limit in (2) taken **before** any large-depth limit.

## 4. Computing the endpoint trace

Use orthonormal four-dimensional Fourier transforms, link origins as phases and an unscaled gradient symbol $g_\rho(q)=e^{iq_\rho}-1$. For a coarse frequency $q$ the fine aliases are $k=q/2+\pi\ell$ with $\ell\in\{0,1\}^4$. At zero background the two endpoint connectors together are a coarse gradient, since the offset and its order are sampled with the same law in every direction. Consequently on a transverse covector $v$ ($g(q)^*v=0$) the adjoint of the observation has components
$$
 (Q^*v)_\rho(k)=\frac14(1+e^{-ik_\rho})\prod_{j=1}^3\cos^2(k_j/2)\ v_\rho(q).
$$
The factor $1/4$ is the orthonormal decimation factor. The answer is again transverse, since gradients restrict to gradients. In particular one may iterate this formula with no interposed projections. Define
$$
 \begin{split}
 s_i&=\sin^2(q_i/2),\qquad \omega(q)=4\sum_i s_i,\qquad d_\rho=1/\kappa_\rho,\\
 w_\rho(k)&=\tfrac14\cos^2(k_\rho/2)\prod_{j=1}^3\cos^4(k_j/2),\\
 (\mathcal L f)_\rho(q)&=\sum_{k} w_\rho(k) f_\rho(k),\\
 f_{0,\rho}&=1/\omega,\qquad f_{j+1}=d+\mathcal L f_j,\qquad
 h_J=\sum_{h=0}^{J-1}16^{-h}\mathcal L^h d .
 \end{split}                                                        \tag{6}
$$

For $q\ne0$ the inverse of $K_J$ on the transverse space is the compression of $\operatorname{diag} f_J$. Indeed, in the flat quadratic action one can use the fine field and all independent pin residuals as variables. Then the final field is their successive linear propagation and summation. Testing with a final transverse covector annihilates the free gradients, and the variance from the fine field is tested only on transverse fine components where the inverse Wilson quadratic form is $1/\omega$. Each independent pin residual adds $d$. Equivalently complete squares against the transverse covector in the unconstrained quadratic form. The resulting quadratic dual gives exactly (6). The kernel of $K_J$ contains the gradients and at zero momentum the constants as well. By inversion on the complement, putting $y_\rho=1/f_{J,\rho}$, one gets
$$
    (K_J)_{\rho\rho}
        =y_\rho-\frac{s_\rho y_\rho^2}{\sum_i s_i y_i} .              \tag{7}
$$
For example the full inverse of a compressed positive diagonal on $g^\perp$, extended by zero on $g$, is $Y-Ygg^*Y/(g^*Yg)$ with $Y=\operatorname{diag} y$.

In the trace from (4) and (5) the same propagation now starts at each masked pin residual rather than the initial Wilson field. The direction mask travels untouched through the multipliers of $Q^*$ on transverse tests. Since $K_J$ annihilates gradients this gives
$$
 \boxed{\displaystyle
 C_J^{\rm plane}
   =\frac3{32}\left\langle\sum_{\rho\in\mathcal B}
                   (K_J)_{\rho\rho}\,h_{J,\rho}\right\rangle_q .}     \tag{8}
$$
The factors are the three colors, the half log determinant and $1/16$ from (5). The brackets mean normalized Brillouin-zone integration. The expressions are separately even in each coordinate so it suffices to average over $[0,\pi]^4$. The point $q=0$ is immaterial.

## 5. The pole and the bounded remainder

Direct alias summation gives $S_\rho=(\mathcal L\mathbf1)_\rho$:
$$
 S_0=\tfrac14\prod_{j=1}^3(1-s_j/2)\le\tfrac14,\qquad
 S_i=\tfrac12(1-3s_i/4)\prod_{1\le j\le3,\ j\ne i}(1-s_j/2)
       \le\tfrac12\quad (i>0).
                                                                    \tag{9}
$$
To apply this contraction one must first subtract the pole. We claim
$$
           -1/4\le(\mathcal L f_0)_\rho-f_{0,\rho}\le1/8 .            \tag{10}
$$
For the principal alias put $z_i=\sin^2(q_i/4)\le1/2$, so $s_i=4z_i(1-z_i)$, and $p_i=2\mathbf1_{i>0}+\mathbf1_{i=\rho}$. The ratio of the principal term to $1/\omega(q)$ is
$$
 \prod_i(1-z_i)^{p_i}\left(1-\frac{\sum z_i^2}{\sum z_i}\right).
$$
It lies between $1-\sum s_i$ and 1. In fact replace the last factor by $1-\max z_i$ for a lower bound, adding at most one to one exponent. Now use $1-(1-z)^4\le4z(1-z)$ on $[0,1/2]$ and sum the losses. This proves the lower estimate in (10).

All other aliases have $\omega(k)\ge2$. Their weights sum to at most $1/4$. For time this follows from (9). For a spatial direction their sum is
$$
 \tfrac12\prod_{i>0}[(1-z_i)^{p_i}+z_i^{p_i}]
             -\tfrac14\prod_{i>0}(1-z_i)^{p_i}.
$$
For $p=2,3$, $(1-z)^p+z^p\le(1+(1-z)^p)/2$. Also $((1+x)/2)((1+y)/2)\le(1+xy)/2$ for $x,y\in[0,1]$. This proves the upper estimate.

It follows by induction using (6), (9) and (10) that for every $J\ge0$
$$
   f_0-a\le f_J\le f_0+5/12,\qquad
             a_0=1/12,\quad a_i=1/3\ (i>0).                          \tag{11}
$$
Also $f_J\ge d$ for $J\ge1$. In particular $f_J$ converges after subtraction of the common pole, with uniform error at most $(5/12)2^{-J}$, by comparing $f_{J+n}$ with $f_J$ using (11) at step $n$. The inverses of the compressions have norm at most 12 after the first step. The inverse identity gives an error at most $60\,2^{-J}$ in $K_J$. For $h_J$ the bounds are
$$
 d_0\le h_{J,0}\le d_0\left(1+\frac{S_0}{16-1/4}\right),\qquad
 d_i\le h_{J,i}\le (32/31)d_i,\quad i>0 ,
$$
and each remaining tail after $J$ terms is at most $(32/31)d_\rho\,32^{-J}$. In (8) one can use $(K_J)_{\rho\rho}\le1/d_\rho$. The resulting error is bounded by
$$
 \tfrac3{32}\left(60\max\{(3/16)(64/63),\ (2/12)(32/31)\}
                             +2(32/31)\right)2^{-J}<1.4\,2^{-J}.
$$

## 6. Enclosures over cells and depths

Here is why endpoint evaluations suffice for the numerical certificate.

1. Each $f_{J,\rho}$ decreases weakly in each $q_i\in[0,\pi]$. It is a series with nonnegative coefficients in $x_i=\cos^2(q_i/2)$. This holds for $(16-4\sum x_i)^{-1}$ by the geometric series. Multiply by the alias weights, substitute the two child values $(1\pm\sqrt{x_i})/2$ for each coordinate and sum over all signs. Odd powers of each square root cancel, leaving nonnegative coefficients. Apply first to finite partial sums and then use monotone convergence. The value at the pole is interpreted by a limit.
2. For $J=1$ use (6) directly. For **all** $J\ge2$ start at $f_{J-2}$ with (11), apply $d+\mathcal L$ twice and bound the intermediate result below also by $d$. The negative constant in the first lower calculation is subtracted using an upper bound for $S_\rho$. The function being enclosed is monotone even when the enclosing expressions themselves have not been shown monotone.
3. Upper $f$ at the low angle corner bounds the compressed inverse below on the whole cell, by order reversal at fixed $g$. Use the reverse choices for an upper bound. At the origin use zero for the lower inverse. For fixed positive $y$, (7) for time increases with spatial $s_i$ and decreases with $s_0$. The spatial trace is increasing in $s_0$ and is linear-fractional in each remaining $s_i$, so test the corners. These trace bounds, combined with the bounds on $h_J$ above, suffice because spatial permutation symmetry **after integration** replaces the sum over two spatial directions by $2/3$ of the spatial sum. For $J=1$ use $h_1=d$.
4. The [verifier](scripts/wilson_radial_determinant.py) covers the $16^4$ cells of side $\pi/16$, grouping spatial permutations with multiplicity. It encloses the squared sines by half angles and integer square roots. Fixed-point products and quotients round outwards, with units $1/(3\cdot2^{38})$ and independently $1/(3\cdot2^{54})$. The seven-place output agrees at both precisions. The lower and upper endpoints and the spatial-minus-temporal lower margins are recorded in [the data file](data/wilson_radial_determinant.json). Run **python3 -B scripts/wilson_radial_determinant.py** to check it. The [Lean file](UnifiedTheory/Audit/WilsonRadialDeterminant.lean) checks scalar inequalities only. The operator argument and the integer loop require separate review.

This identifies one term that cannot by itself cause a linearly accumulating drift. It leaves open uniform estimates on the interacting remainder, including the rough part of the observation law, through a number of steps growing with $b$.
