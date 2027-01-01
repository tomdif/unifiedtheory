# A Gaussian estimate for the small-field integral and a four-plaquette obstruction

26 December 2026 (New York) · Proof for review · [Gemini Route D, MH4L](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4L_BALABAN_1STEP_AF_AND_POLYMER_CONTRACTION.md) · [Route D implementation](mass_gap_swarm_20261221/route_d_rg_bridge/verify_mechanism_hunt4l.py) · [Verifier](scripts/wilson_gaussian_tilt.py) · [Record](data/wilson_gaussian_tilt.json) · [Finite inequalities](UnifiedTheory/Audit/WilsonGaussianTilt.lean)

## 1. Issue and replacement

In §3.2 of MH4L a connected tree of $n$ sites is charged a factor $O((\log b)^2/b)$ for **each** of its $n-1$ bonds, by taking a gradient bound at each end of a differentiated covariance. At a vertex incident to two bonds the differentiation also produces a second derivative of the *same* vertex potential. At three bonds there are third derivatives. These terms do not carry a separate $b^{-1/2}$ per derivative. The code evaluates the proposed majorant at high precision. The bound of the activities by that majorant needs a different proof. Section 2 gives an explicit obstruction using ordinary Wilson vertices.

Here is an alternative estimate for the **total log integral** under specified Gaussian input bounds. It applies to the Wilson nonlinear plaquette terms on top of a centered quadratic law, including a sharp link cutoff and the Haar factors. For volume $N$ in fine sites it gives
$$
        -N L(b)\le \log I_{\rm sf}\le N U(b),\qquad
                  L(b),U(b)=O(b^{-1}).                          \tag{1}
$$
No analyticity of a cutoff and no lower spectral bound on the covariance are needed. At the numerical covariance bounds in MH4L and allowing a factor $5/4$ on the **individual plaquette coefficients**, we obtain

| $b$ at least | Uniform upper bound on $|\log I_{\rm sf}|/N$ |
|---:|---:|
| $55,000$ | $.019415$ |
| $3,000,000$ | $.00014102$ |
| $5,400,000$ | $.00007628$ |
| $1,291,983,382$ | $2.960\,10^{-7}$ |
| $600,000,000,000$ | $6.338\,10^{-10}$ |

These are per-site pressure estimates. In particular the table cannot be substituted for a bound on a sum of **absolute values of local interactions**, on the derivative of the local $F^2$ coefficient, or on the total error over exponentially many sites. We give a weighted version useful for other interactions in §6.

## 2. Four cubic vertices

Take four disjoint positively oriented $(1,2)$ plaquettes on the side-eight torus with bases $0,2e_1,2e_2,2e_1+2e_2$. At each keep three oriented links variable and the last link fixed at the identity. The variables $x,y,z$ in the three factors of a plaquette at a site $v$ are vectors in $\mathbb R^3$. Incorporate inversions into their signs. Put $s=1/(2\sqrt b)$ and let $\sigma$ denote the Pauli matrices. The cubic term in the Wilson price
$$
 b\big[1-\tfrac12\operatorname{Tr}
        (e^{is x\cdot\sigma}e^{is y\cdot\sigma}e^{is z\cdot\sigma})\big]
$$
is $-D_v/(8\sqrt b)$ with $D_v=x\cdot(y\times z)$. Indeed products with one Pauli matrix have zero trace, the square of a real Pauli vector is scalar, and the normalized trace of three is $iD_v$.

Order the three legs at each vertex by the other vertices in increasing order. For every unordered pair $vw$ of vertices take the two vectors assigned to that pair jointly Gaussian with individual covariances $.1 I_3$ and cross covariance $\delta I_3$, $\delta=.001$. The six pairs are independent. All other variables are zero. This is a positive semidefinite Gaussian covariance with absolute block row sum $.101$, diagonal bound $.1$, and very short range. For example even weighting a cross entry by $e^{8(1.10)}$ leaves a sum below $7<27$. Link start distances on the assigned pairs in the ordinary sum metric are at most six. Singular directions can be avoided by giving the remaining links small independent variances. An unmatched fourth leg then drops out of the leading connected term by centering.

Any product on a nonempty proper subset of these four vertices has mean zero. At least one Gaussian vector has no partner in that subset. In the product of all four determinants, each nonzero term assigns a color to each edge of the complete graph on four vertices, with three different colors at every vertex. There are six choices, each a permutation of the three opposite-edge pairs. The products of the four alternating signs all agree, and the indicated orders give sign $+1$. Hence
$$
 \operatorname{cum}(D_1,D_2,D_3,D_4)=6\delta^6,\qquad
 \operatorname{cum}(v_{1,3},v_{2,3},v_{3,3},v_{4,3})
                  =\frac{6\delta^6}{8^4 b^2}.                   \tag{2}
$$
At $b=10^{80}$ the exact cubic cumulant exceeds $16 e^{4(1+6(5/4)\varepsilon_p)}[(24(5/4)g_1)^2\cdot27]^3$ by more than $10^{28}$ times, using even the enlarged bond in the implementation comments and the size weight. This numerical illustration concerns the cubic terms. The same obstruction holds for the actual local factors. Write $v_v$ for the full remainder after quadratic subtraction. Use either the Gaussian conditioned to the four groups of link balls of radius $R=\sqrt{1.76\log b}$, or put the cutoff in each vertex weight. In the former description
$\sqrt b(e^{-v_v}-1)\to D_v/8$ in every fixed finite moment under the conditioned laws. Indeed $|v_v|\le C R^3/\sqrt b=o(1)$ there, the scaled difference is bounded by a fixed cubic in the link norms and the conditioning probability tends to one. With a cutoff in the weight instead, terms involving a failed link ball are $o(b^{-2})$ even before the connected subtraction for these variances. For example Markov's inequality at exponent $3|x|^2$ costs a constant times $b^{-5.28}$. The surviving factors are uniformly bounded. Thus the four-site cumulant of the weights has the leading term in (2). One may equivalently use the mixed coefficient in the log of the expectation of $\prod_v(1+t_v(e^{-v_v}-1))$.

There are only 16 labeled trees. A bound by their products of three proposed bond factors, even with any fixed additional constant, is $O((\log b)^6/b^3)=o(b^{-2})$. This example tests the general tree step from the displayed propagator and derivative bounds. It makes no claim that this sparse covariance is the actual inverse of the blocked Wilson Hessian. A proof using further identities of that Hessian would need to specify and exploit them. The example also leaves open a summable, weaker tree bound.

**Two other points in the implementation.** In the comments around lines 1495–1517 the geometric ratio with the size weight $e^{|X|}$ includes an extra $e$ compared with the implemented ratio. That step alone would need a fresh numerical comparison if that size weight is used. Also, in §1.1 of MH4L the quadratic cancellation survives for actual products of fine links, but the next remainder is generally cubic. For example on a pure gauge background with endpoints chosen so that every path product is $M=e^{i\epsilon\sigma_1}e^{i\epsilon\sigma_2}$, take $V=e^{i\epsilon\sigma_3}$. Since $|M|=1$, the scaled pin cost is exactly
$1-\cos^3\epsilon+\sin^3\epsilon=\tfrac32\epsilon^2+\epsilon^3+O(\epsilon^4)$.
The statement with remainder $O(\epsilon^4)$ would require a restriction on the path coordinates. The quadratic coefficient and the suppression factor $\eta^2/(1+\eta^2)$ for the quadratic radial contribution are unaffected.

## 3. The integral and its derivative bounds

On a four-dimensional unit hypercubic torus use $4N$ positive links and $6N$ plaquettes with the ordinary incidences. Take sides at least four for convenience. Let $X=(X_e)$, $X_e\in\mathbb R^3$, be a centered Gaussian of covariance $G$ satisfying
$$
                 \|G\|_{2\to2}\le M,\qquad G_{ee}\preceq a I_3 .
$$
An absolute block row bound $M$ suffices by symmetry. The numbers used below are $M=4.61,\ a=.22$. These are assumptions on the input. The argument does not derive them for any particular pin or gauge fixing.

At arbitrary fixed link backgrounds insert $e^{iX_e\cdot\sigma/(2\sqrt b)}$ on each link, with the inverse convention for a reversed link. For each plaquette let $v_p$ be the price $b(1-\tau(U_p))$ minus its entire Taylor polynomial through degree two at $X=0$, and $v_{p,3}$ its homogeneous cubic. For $|c_p|\le c$, set
$$
 \begin{split}
  V&=\sum_p c_p v_p,\quad \Omega=\{\max_e|X_e|\le R\},
       \qquad R=\sqrt{8a\log b},\\
  I_{\rm sf}&=\mathbb E_G\left[{\bf1}_\Omega e^{-V}
      \prod_e\left(\frac{\sin r_e}{r_e}\right)^2\right],
                  \qquad r_e=|X_e|/(2\sqrt b).                    \tag{3}
 \end{split}
$$
The constant at zero in the Haar density has been removed. The Gaussian normalization, linear terms, saddle value and any FP determinant or pin vertices must be accounted for elsewhere. If working in a different chart, its Jacobian may also differ from (3).

Write $m_p=\frac14\sum_{e\in p}|X_e|$. Unitarity and Taylor's integral remainder give
$$
 |v_p-v_{p,3}|\le \frac{2}{3b}m_p^4,\qquad
                |\nabla_e v_p|\le \frac{m_p^2}{\sqrt b}\quad(e\in p). \tag{4}
$$
For the first bound take four radial derivatives. For the second take one link directional derivative of unit length and two radial derivatives before integrating the remainder in the gradient. The respective bounds on the differentiated price are
$b(2m_p/\sqrt b)^4$ and $b(2\sqrt b)^{-1}(2m_p/\sqrt b)^2$, divided by $4!$ and $2!$ in the estimates. The product rule is valid without commuting increments. In a single exponential the derivatives are sums over insertion orders on an ordered simplex, with unitary factors between insertions. Simplex volume cancels the number of permutations. The normalized trace costs at most the operator norm.

## 4. Lower estimate with a sharp cutoff

We give details of the Gaussian conditioning used here. Conditioning a centered Gaussian on any symmetric convex set of positive probability makes each absolute one-dimensional projection stochastically smaller. Work in independent standard normal coordinates on its support. For a fixed direction use the slice mass $f(s)$ obtained by integrating the Gaussian density in the orthogonal directions over the section at $s$. It is even and log concave, hence nonincreasing on $s\ge0$. Tilting the absolute normal by this decreasing function has the stated effect by the two-sample covariance identity.

For completeness the log concavity follows by integrating out one coordinate at a time. First replace the closed convex indicator by $\exp(-n\,{\rm dist}(x,\Omega)^2)$, then take limits. For two positive continuous integrable slices $f_0,f_1$ of masses $a_0,a_1$ in the coordinate to be integrated, use their normalized inverse distribution functions $x_0(u),x_1(u)$. At parameter $t$ substitute $(1-t)x_0(u)+tx_1(u)$ in the intermediate integral. The integrand is at least $f_0(x_0)^{1-t}f_1(x_1)^t$ by joint log concavity. The Jacobian is at least $(a_0/f_0(x_0))^{1-t}(a_1/f_1(x_1))^t$ by weighted arithmetic and geometric means. This gives the required log concavity after integration. All slices being integrated have the Gaussian factor in that coordinate.

Consequently, after conditioning on any preceding link balls, $\mathbb E|X_e|^2\le3a$ and $\mathbb E|X_e|^4\le15a^2$. To obtain the latter, average the fourth power of one projection over the unit sphere in $\mathbb R^3$, which gives $|X_e|^4/5$. Likewise
$\mathbb E\exp(|X_e|^2/(4a))\le 2\sqrt2$ by first expressing the exponential as the average of $\cosh(g\cdot X_e/\sqrt{2a})$ for a standard normal three-vector $g$. Conditioning the balls successively gives
$$
 \Pr(\Omega)\ge (1-2\sqrt2\, b^{-2})^{4N}.
$$
On $\Omega$ assume $R/(2\sqrt b)\le1$. There $-2\log(\sin r/r)\le r^2$ by $\sin r/r\ge1-r^2/6$ and $-\log(1-x)\le x/(1-x)$. Use Jensen under the conditional Gaussian, which is still symmetric. Every cubic has zero mean. From (4) and $m_p^4\le\frac14\sum_{e\in p}|X_e|^4$ we obtain the lower half of (1) with
$$
          L(b)=-4\log(1-2\sqrt2\, b^{-2})
                        +\frac{60 c a^2+3a}{b}.                  \tag{5}
$$
Use $2\sqrt2\,b^{-2}<1$ throughout.

## 5. Upper estimate by a Gaussian tilt

Project each $X_e$ radially to the ball of radius $R$, writing $y_e$ for the projection and $u_e=|y_e|$. Put $F(X)=-V(y)$ and
$$
         A=6c,\qquad \rho=\frac{M A R}{\sqrt b}<1.
$$
Since the projection is a contraction and there are six incidences per link, Cauchy–Schwarz and (4) give
$$
 \begin{split}
  |\nabla F|^2
    &\le\frac{6 c^2}{b}\sum_e\sum_{p\ni e}m_p(y)^4
      \le \frac{A^2}{b}\sum_e u_e^4,\\
  \mathbb E F&\le 60 c a^2 N/b.                                  \tag{6}
 \end{split}
$$
For the second inequality on the first line each plaquette contributes four times. The mean bound again uses oddness at degree three.

Write $\mathbb E_t$ for expectation tilted on the full Gaussian space by $e^{tF}$, $0\le t\le1$. For $k=2,4$ set $H_k=\mathbb E_t\sum_e u_e^k$, $H_0=4N$. Test Gaussian integration by parts with the vector $h_e=y_e u_e^{k-2}$. Then
$$
 H_k\le \mathbb E_t X\cdot h
     = \mathbb E_t\operatorname{Tr}(G Dh)
                       +t\,\mathbb E_t h\cdot G\nabla F
     \le (k+1)a H_{k-2}+t\rho H_k .                               \tag{7}
$$
Indeed $Dh$ is block diagonal and positive semidefinite, of trace at most $(k+1)u_e^{k-2}$ on each block. The projection sets the radial derivative to zero outside the ball and reduces the two tangential eigenvalues. For $k=2$ use $\sum u_e^4\le R^2\sum u_e^2$ in (6). For $k=4$ use $\sum u_e^6\le R^2\sum u_e^4$ in $|h|^2$. This proves the last term of (7) in both cases. The test functions are Lipschitz on each fixed finite lattice. The spheres of positive radius have zero Gaussian mass even for singular covariance, and Gaussian integration by parts can be applied in independent normal coordinates. It follows that
$$
             H_4\le \frac{4N\cdot15a^2}{(1-t\rho)^2}.
$$

Here is the remaining entropy calculation. For a positive bounded function $f$ bounded below on standard Gaussian space, use the averaging operator
$P_s f(x)=\mathbb E f(e^{-s}x+\sqrt{1-e^{-2s}}Y)$, with $Y$ an independent standard Gaussian. Differentiating in $s$ and integrating by parts, the derivative of $\mathbb E[(P_s f)\log(P_s f)]$ is $-\mathbb E[|\nabla P_s f|^2/(P_s f)]$. The derivative identity follows from $\partial_s P_s f=(\Delta-x\cdot\nabla)P_s f$. By Cauchy–Schwarz this last positive integrand without the minus sign has expectation at most $e^{-2s}\mathbb E(|\nabla f|^2/f)$. Integration to infinity proves $\operatorname{Ent}(f)\le\frac12\mathbb E(|\nabla f|^2/f)$. For bounded Lipschitz $f$ with positive lower bound, smooth first with $P_\epsilon$ and then pass to the limit by the same gradient bound.

Apply this in independent coordinates to $f=e^{tF}$ and put $\psi(t)=\log\mathbb E e^{tF}$. Thus
$$
   \frac{d}{dt}\frac{\psi(t)}{t}
     \le\frac12\mathbb E_t (\nabla F)^T G\nabla F
     \le \frac{2N M A^2\cdot15a^2}{b(1-t\rho)^2} .
$$
Integrate from zero, where the quotient extends to $\mathbb EF$. The indicator and Haar factors in (3) are bounded by one and the extension agrees on the ball. This proves (1) with
$$
          \boxed{U(b)=\frac{60 c a^2}{b}
                         +\frac{30 M A^2 a^2}{b(1-\rho)}.}        \tag{8}
$$
The denominator has first power because the integration retains $t$. For $b>e$ the ratio $(\log b)/b$ decreases, so checking the left endpoints suffices for the table.

## 6. Other vertex lists and what would be needed for the flow

Suppose the Wilson factor is replaced by an explicit list of trace paths $\ell$, including repetitions of a link, with coefficients $c_\ell$, lengths $l_\ell$, multiplicities $n_{\ell e}$, and the same quadratic subtraction. The actual two incidence costs sufficient in (5)–(8) are
$$
 A=\max_e\sum_\ell n_{\ell e}|c_\ell|\,(l_\ell/4)^2,\qquad
 B=\max_e\sum_\ell n_{\ell e}|c_\ell|\,(l_\ell/4)^3 .
$$
Replace $60 c a^2$ by $10 B a^2$ everywhere and use this $A$ in (6)–(8). To see this, use $\bar u_\ell=l_\ell^{-1}\sum_e n_{\ell e}u_e$. Each differentiated occurrence costs $(l_\ell/4)^2\bar u_\ell^2/\sqrt b$ and each fourth-order remainder costs $2(l_\ell/4)^4\bar u_\ell^4/(3b)$. For the gradient use the symmetric nonnegative matrix
$$
     J_{ef}=\sum_\ell |c_\ell|(l_\ell/4)^2
                                         \frac{n_{\ell e}n_{\ell f}}{l_\ell}.
$$
Its row sum is at most $A$ and it sends the vector $(u_f^2)$ to an upper bound on the link gradients times $\sqrt b$. For the mean use $\bar u_\ell^4\le\sum_e n_{\ell e}u_e^4/l_\ell$ and sum first at each link. This gives the coefficient $4\cdot15\cdot (2/3)/4=10$ before $B a^2$. In particular a multiplier fitted to quadratic terms alone needs additional justification for long paths.

Extra interactions are admissible if the combined clipped log perturbation has the first bound of (6), and the absolute values of its ordinary mean and of its mean on the conditioned Gaussian are bounded by a specified $N D/b$. Use $D$ for $10Ba^2$ in that case. The even terms of the pin normalization and the Jacobian should be accounted for with their true signs and scalings. The magnetic, gauge and pin Hessians enter the proposed calculation through the **actual** covariance bounds.

The logarithm here is normalized per fine site before subtraction at another background. One may bound a difference between two such logarithms with common bounds by $N(L+U)$. To project that difference onto a small long-wave field-strength coefficient one needs a bound proportional to its squared amplitude or another controlled projection. Multiplying a plain per-site bound by $32/6$ does not give that estimate. To iterate a one-step computation one also needs spatially localized estimates on the law that is actually produced, the terms omitted from (3), and control of the complement of the small-field integral. Neither the contraction of all these terms nor the continuum gap follows from (1).

### Reproduction

~~~sh
python3 -B scripts/wilson_gaussian_tilt.py
~~~

The verifier contracts the alternating tensors in (2) with integer arithmetic and checks the coefficient, the failure of the proposed cubic estimate at a witness value, the pin expansion and the numerical envelopes at two precisions. The Lean file verifies selected finite inequalities. The path derivatives, Gaussian conditioning, entropy argument and comparison of hypotheses are mathematical arguments for review.
