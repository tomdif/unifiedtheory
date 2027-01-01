# A bound on all transverse differences of Wilson plaquettes

30 December 2026 (New York) · Proof for review · [Earlier midpoint estimate](WILSON_MIDPOINT_DOMINATION.md) · [Product of crossings](WILSON_MIDPOINT_JACOBIAN.md) · [Application to two sign lists](WILSON_SPARSE_SLAB_SIGNS.md) · [Checks](scripts/check_wilson_transverse_face_bound.py) · [Record](data/wilson_transverse_face_bound.json) · [Lean](UnifiedTheory/Audit/WilsonTransverseFaceBound.lean)

## 1. Finite result

Consider the ordinary four-dimensional periodic $SU(2)$ Wilson integral $\mu$ on a rectangle with periods at least four, probability Haar on positive links and density proportional to $\exp(b\sum_f W_f)$ with $W_f$ the plaquette half-trace and $b\ge1$. Use one positive orientation per coordinate plane. Fix an axis $j$. For arbitrary real coefficients on faces not containing $j$ the following holds with a universal finite $C$,
$$
 \boxed{\displaystyle
 \log\mathbb E_\mu\exp\left(\sum_{f\perp j} c_f(W_f-W_{f+e_j})\right)
                  \le \frac Cb\sum_{f\perp j}c_f^2.}                \tag{1}
$$
Here $f\perp j$ means that the square is in a slice of the $j$ clock. Coefficients can vary from slice to slice. The estimate is independent of volume, aspect ratio and the number of overlapping faces. It uses no earlier trace or pressure assumption.

For any law $\nu$ of finite relative entropy with respect to $\mu$ put $u_f=\mathbb E_\nu W_f$. Then
$$
 \boxed{\displaystyle
 \sum_{f\perp j}(u_f-u_{f+e_j})^2\le \frac{4C}{b}D(\nu\Vert\mu).}    \tag{2}
$$
Indeed Jensen after changing measure bounds the tilted mean of the exponent by its log moment plus the relative entropy. Choose $c_f=b(u_f-u_{f+e_j})/(2C)$. Averaging over a message replaces the divergence by the information of the message about the field. A constant signal has zero differences, so (2) alone cannot exclude it.

## 2. An unbiased function of the other cut

Read $j$ as time. Put the spatial links at the two ends of one step in a common frame, denoted $X,Y$ in unit quaternion coordinates. The crossing weight up to a constant is $K(X,Y)=e^{-b|X-Y|^2/2}$. Write $F(X)=\sum_f c_f W_f(X)$ over that slice. Each plaquette is multilinear in four distinct links in real coordinates, with quaternion conjugation for backward links. We need an extension $\widehat F$ to Euclidean arrays with
$$
       \mathbb E_\eta\widehat F(X+\eta)=F(X),\qquad
       {\rm Lip}(\widehat F)^2\le16a_b^{-8}\sum_f c_f^2,
                 \qquad \eta\sim\mathcal N(0,I/b).                 \tag{3}
$$

Let $g(v)=v/\max(1,|v|)$ be projection onto the unit ball in four dimensions. Isotropy gives $\mathbb E g(x+\eta_e)=a_b x$ at each unit vector $x$, with $\eta_e$ one slot of the noise. Subtract $\mathbb E g(\eta_e)=0$ and take the component in direction $x$. Projection is monotone, so each difference in this component is nonnegative. On $|\eta_e|\le1/4$ it is at least $3/5-1/4=7/20$. The event has probability at least $\Pr(|\mathcal N(0,I_4)|\le1/4)>0$. Thus $\inf_{b\ge1}a_b>0$.

Take $\widehat F(v)=a_b^{-4}F(g(v))$, applying $g$ separately to each slot. The four independent noises and multilinearity give the first assertion in (3). Telescoping the four factors on the unit ball bounds each plaquette difference by the sum of its four input distances. The projection is 1-Lipschitz, and each spatial link in three dimensions occurs in four faces. Thus the squared Lipschitz constant is bounded by
$$
   a_b^{-8}\sum_e\left(\sum_{f\ni e}|c_f|\right)^2
                              \le 16a_b^{-8}\sum_f c_f^2 .
$$

Use the Gaussian factorization from [the midpoint identity](WILSON_MIDPOINT_JACOBIAN.md#2-two-independent-changes-of-variables-on-one-step),
$$
 l_z(X)=e^{-b|z-X|^2},\quad d\Lambda(z)=(2b/\pi)^{d/2}dz,\quad
 l_z(X)l_z(Y)d\Lambda(z)=K(X,Y)\,\mathcal L((X+Y+\eta)/2)(dz),
$$
where $d$ is the real dimension of a cut. Crucially $2z-X=Y+\eta$ and $2z-Y=X+\eta$ on the right. Define positive functions
$$
       A_\pm(z,X)=l_z(X)\exp\left[\pm\frac12
                        (F(X)-\widehat F(2z-X))\right].
$$
They satisfy the following kernel inequalities pointwise.
$$
 \begin{aligned}
  \int A_+(z,X) A_-(z,Y)d\Lambda(z)
       &\ge K(X,Y)e^{F(X)-F(Y)},\\
  \int A_\pm(z,X) A_\pm(z,Y)d\Lambda(z)
       &\le K(X,Y)\exp\left(\frac{2\pi^2 a_b^{-8}}b
                                              \sum_f c_f^2\right).
 \end{aligned}                                                     \tag{4}
$$
For opposite signs the exponent under the conditional Gaussian has mean $F(X)-F(Y)$ by (3), so Jensen gives the lower bound. For equal signs the exponent has mean zero. As a function of the **common** $\eta$ its Lipschitz constant is at most $\operatorname{Lip}(\widehat F)$. The Gaussian inequality below and (3) prove the upper bound.

For completeness let $G$ be Lipschitz with mean zero at $\eta$ and let $\eta'$ be an independent copy. Jensen gives $\mathbb E e^{G(\eta)}\le \mathbb E e^{G(\eta)-G(\eta')}$. Set $X_t=\eta'\cos t+\eta\sin t$ for $0\le t\le\pi/2$. Write the difference as the integral of $\nabla G(X_t)\cdot\dot X_t$. Jensen in uniform $t$ introduces a factor $\pi/2$ in this exponent. At each $t$ the velocity is independent of $X_t$ and distributed as $\eta$. Its Gaussian moment gives
$$
           \mathbb E e^{G(\eta)}
                      \le e^{\pi^2{\rm Lip}(G)^2/(8b)} .
$$
Smooth approximation at fixed dimension justifies the integral for Lipschitz functions by convolution, preserving the Lipschitz bound and passing to the limit by linear growth.

## 3. Closing every row at once

Let $p$ be the integer period in the chosen direction. Use $M$ for multiplication by the spatial half-weight and $\Pi$ for averaging the cut over vertex gauges. The ordinary transfer is $T=\Pi M K M\Pi$. Each desired insertion $e^{F(X)-F(Y)}$ is separately gauge invariant at the two ends. Thus the Wilson expectation in (1) is a ratio of cyclic traces with the modified rows compressed on both sides by $\Pi$ and denominator $\operatorname{Tr}T^p$. This follows by integrating the time links and splitting each gauge projection between adjacent steps by idempotence.

View $A_\pm$ as integral operators from cut Haar space to $L^2(d\Lambda)$, and put $B_\pm=A_\pm M\Pi$. These are Hilbert–Schmidt since the marks are bounded at any fixed finite array. By positivity of the integration weights, (4) bounds the desired row above pointwise by $B_+^* B_-$. The kernels $B_\pm^*B_\pm$ are pointwise nonnegative and bounded by $e^{d_F}T$, where $d_F=2\pi^2 a_b^{-8}\sum_f c_f^2/b$. The latter two operators are positive semidefinite. Comparing their cyclic integrals at the integer power $p$ gives
$$
    \|B_\pm^*B_\pm\|_{\mathcal S_p}\le e^{d_F}\|T\|_{\mathcal S_p}.
$$
This step uses pointwise kernel order inside a positive integral. No implication from pointwise order to operator order is needed. Schatten Hölder now gives
$$
    \|B_+^* B_-\|_{\mathcal S_p}
       \le \|B_+^* B_+\|_{\mathcal S_p}^{1/2}
           \|B_-^* B_-\|_{\mathcal S_p}^{1/2}
       \le e^{d_F}\|T\|_{\mathcal S_p}.
$$
First replace each row in the cyclic integral by its positive kernel upper bound, then apply trace Hölder with exponent $p$ to all the replacement rows. The denominator cancels since $\|T\|_{\mathcal S_p}^p=\operatorname{Tr}T^p$. This proves (1) with $C=2\pi^2(\inf_{b\ge1}a_b)^{-8}$.

## 4. From entropy to a local average

For a face orientation $\alpha$ write $i,j$ for its two transverse axes. For any real array $u$ let $\bar u_f$ average the $R^2$ translates of $f$ by $s e_i+t e_j$ with $0\le s,t<R$. The full torus counting norm satisfies
$$
       \sum_{f\parallel\alpha}|u_f-\bar u_f|^2
          \le 2R^2\sum_{f\parallel\alpha}
              (|u_{f+e_i}-u_f|^2+|u_{f+e_j}-u_f|^2).              \tag{5}
$$
Indeed each translation is a sum of at most $2R$ first differences along a path. Use Cauchy–Schwarz, translation invariance of counting measure and Jensen. The inequality also bounds the left side restricted to any subset with the same full right side. The averaging square may leave the observed slab.

Apply (5) and (2) to $u_f=\mathbb E_\nu W_f$. For a list $\mathcal F$ of distinct faces and a common number $w$ this gives
$$
 \boxed{\displaystyle
 \sum_{f\in\mathcal F}|\mathbb E_\nu W_f-w|^2
     \le \frac{C' R^2}{b}D(\nu\Vert\mu)
             +2\mathbb E_\nu\sum_{f\in\mathcal F}|\bar W_f-w|^2 .}   \tag{6}
$$
For a product of independent Wilson rectangles add the corresponding bounds, using the sum of the marginal entropies bounded by the full divergence from the product. This is the estimate used to handle information in earlier sign components in [the sparse slab calculation](WILSON_SPARSE_SLAB_SIGNS.md).

## 5. Verification

The [finite checks](scripts/check_wilson_transverse_face_bound.py) test 192 completions of the Gaussian square for linear functions, 1,296 Lipschitz comparisons for overlapping quaternion words, 24 positive finite transfer rings and 108 wrapped averages. The finite rings use six discrete cuts and serve as algebraic tests. The [Lean audit](scripts/CheckWilsonTransverseFaceBound.lean) covers 13 scalar and finite-sum deductions. The unbiased extension, Gaussian integration, gauge projection and trace bounds require analytic review.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_transverse_face_bound.py | diff -u data/wilson_transverse_face_bound.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_transverse_face_bound.py --lean
~~~
