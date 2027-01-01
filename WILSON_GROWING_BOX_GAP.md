# A longer weak-coupling comparison on growing periodic boxes

Research draft · [Periodic pressure](WILSON_PERIODIC_PRESSURE.md) · [Numerical checks](scripts/wilson_growing_box_gap.py) · [Record](data/wilson_growing_box_gap.json) · [Lean algebra](UnifiedTheory/Audit/WilsonGrowingBoxGap.lean)

## 1. Statement and inputs

Take the **isotropic** four-dimensional Wilson action $b\sum_p(1-\operatorname{Tr}U_p/2)$ on a periodic spatial cube of even side $N$ with infinite discrete time. All plaquettes are present. Use probability Haar and the symmetric gauge-projected transfer $T$ with its electric factors divided by $z_b$ as in [the pressure calculation](WILSON_PERIODIC_PRESSURE.md). Let $\lambda$ be its vacuum eigenvalue and $q$ the largest nonvacuum eigenvalue divided by $\lambda$. With $V=N^3$, $\ell=\log(2+b)$ and $\widetilde O$ allowing fixed powers of $\ell$, the proposed comparison is
$$
 \boxed{-\log(1-q)\le \widetilde O(N b^{3/5}),
   \qquad b^{3/10}\le N\le b^{2/5}.}                               \tag{1}
$$
This includes every electric center character. In particular, for every fixed $\alpha<2/5$ within this range, $N\le b^\alpha$ gives $-\log(1-q)=o(b)$. If $\liminf b^{-1}\log(1/a)>0$, then $-\log(q)/a$ diverges on those boxes. Their physical side $aN$ tends to **zero**. At $N$ of order $1/a$ the proof fails. The endpoint power $2/5$ itself does not absorb the logarithms.

**Dependencies.** This is a written proof conditional on the following earlier analytic estimates in the companion project. They are research drafts, without a complete formal verification.

* [Rectangle appendix, (R1) and the trace-power argument (R6)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md). We use polynomially many spatial or slab rectangles and the operator-norm bound for paths missing the marks. A single open box of side $N$ fits below the rectangle cutoff. Single-cut marks may also cross the seam. Full sides are split in two.
* [Periodic comparison, §§2–6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md). We use the linear identities (2)–(6), the estimates on an **open** spatial box in (8)–(12), and the comparison of cut and uncut curls. We check the changes of scale and background below. We do not assume its final gap or a continuum construction.
* The new [periodic pressure bound (P)](WILSON_PERIODIC_PRESSURE.md), which itself uses (R1).

The older [§105.17 estimate](../yang_mills_mass_gap/circle/PROGRAM.md#10517-averaging-the-entry-cost-over-the-physical-endpoint-laws) gave an exponent $O(N^3\ell+N^{3/2}\sqrt{b\ell})$ up to $N=b^{1/3}$. The new argument compares a short restricted return with a much longer unrestricted path. It retains the determinant normalization between them. It never confines every link to a separate small ball on an intermediate time slice.

[The periodic short-slab extension](WILSON_PERIODIC_SLAB.md) replaces the next upper bound and treats larger cubes through $b^{5/12}$, with a different pair of clocks.

## 2. The two time scales

Use
$$
 m=\lfloor b^{1/5}\rfloor,\qquad k=4\lceil b^{2/5}/4\rceil,
 \qquad E=N b^{3/5},\qquad P=T/\lambda .
$$
Use $d$ for the spatial gradient, $D$ for curl, $\Delta=d^*d$, $e=3V$, and $H=2\pi^2 b^{3/2}$. For a clock $j$ define
$$
 \mathcal B_j=H^{e-V}G_j(D)(2\pi j)^{3V/2}
                   \det(\Delta+j^{-2}I)^{-3/2}.
$$
In each real component of singular frequency $s$ of $D$, put $\omega=2\operatorname{arsinh}(s/2)$. Each such component contributes $[2\pi\sinh(j\omega)/\sinh\omega]^{-1/2}$ to $G_j$, with continuous value at zero. Write $L_j(s)=\sinh\omega\,\tanh(j\omega/2)$. The ordinary quadratic action on a $j$-tick slab is
$$
 S_j(z)=\tfrac12\sum_{t<j}\|z_{t+1}-z_t-dB_t\|^2+
                \tfrac12\sum_{t=0}^j{}'\|Dz_t\|^2 ,
$$
with spatial links $z_t$, time links $B_t$ and half endpoint weights. Setting $B=0$, the minimum with identical endpoints $u,u$ is $(u,L_j u)$.

Let $\mathcal A$ be the good cuts with all rectangle marks of §2 of the pressure note. On each such cut choose a spatial gauge, seam signs and $a_i$ as there. Remove the seam signs when **defining** the residual $u$ by
$$
 x_e=c_{i,e}\exp(a_i/N+u_e/\sqrt b),\qquad
 \|u\|_\infty\le\ell^C .
$$
Here $c_{i,e}$ is the winding sign on its closing seam and one elsewhere. The signs remain in the actual physical boundary conditions. A measurable choice can be made from the interpolation and fixed tie conventions. Equivalently pick on the compact gauge quotient using a countable dense set with a slightly enlarged bound. Set
$$
 f(x)=\mathbf1_\mathcal A(x)\exp(-(u,L_m u)/2),\qquad
 g=(\lambda^{-m}\mathcal B_m)^{1/2} f .
$$
We will obtain a nonnegative symmetric kernel $G$ with
$$
 \|P^m-G\|\le b^{-10},\qquad G\le e^{\widetilde O(E)}g\otimes g
 \ \text{on }\mathcal A^2,\qquad
 P^k\ge e^{-\widetilde O(E)}g\otimes g .                            \tag{2}
$$
The last two comparisons concern **kernel values**, not positive-semidefinite order.

## 3. Upper comparison at the short time

Take $G$ to be $P^m$ restricted to regular paths on the one open box obtained by omitting the closing links. The time slab has length $m<N$. For (R6) take alternating slabs of an even trace power so the required marked rectangles are vertex-disjoint, then sum their polynomially many possible locations. This gives the first assertion of (2) by increasing the mark constant. The analogous single-cut argument bounds the missing squared mass of any unit eigenvector of ratio at least $1/2$ by $2b^{-10}$. This uses the direct disjoint-rectangle version of (R1), valid since all periods in the trace power exceed $C\ell$. No large-volume hypothesis from the earlier final estimate is needed.

Drop the prices of faces that use closing links. At fixed temporal connections the $m$-step normalized kinetic density of each closing link is at most $z_b^{-1}$ by convolution. Their total log cost is $O(N^2\ell)$. The remaining open-box integral admits the upper comparison of §§4–5 in the periodic note. Indeed its regular fields have an open representative of sup size $\widetilde O(1/\sqrt b)$ by rectangle interpolation, $N\ell^C/\sqrt b\to0$ for any fixed $C$, and $m\le N$. The short time direction may be reflected to a comparable length for interpolation. Reflected backtracking cancels and produces only shorter temporal rectangles. The orbit contraction, the rooted resistance estimate and the endpoint gradient Jacobian in (8)–(10) thus apply with $R=N$. Their log cost and the tube Taylor error are $\widetilde O(mV/\sqrt b)$.

**Endpoint price.** One must refine the fourth-power error of (11) there. The actual endpoint scaled logarithm on the open box is $w_e=\sqrt b\,a_i/N+u_e$. The added constant field is an exact gradient on the open box, hence $L_{m,\rm open}w=L_{m,\rm open}u$. If $a$ is the endpoint in the regular tube, let the gauge change be $e^{w_e/\sqrt b}=g_i e^{a_e/\sqrt b}g_j^{-1}$ on edge $ij$. The link differences of $g$ are $O(1/N)$ by the endpoint bounds. Apply the affine map of the periodic note to the minimizing equal-end linear path for $a$,
$$
 z_{t,e}\mapsto\sqrt b\,\operatorname{Im}(g_i g_j^{-1})
                       +\operatorname{Im}(g_i z_{t,e}g_j^{-1}).
$$
Time differences contract. The path has sup size $\widetilde O(1)$ by the open gradient projector and maximum principle. In each curl the constant term has error $O(\sqrt b/N^2)$ by telescoping the linear differences around the face. The variable part differs from the original up to a common conjugation by $\widetilde O(1/N)$. Correcting the endpoints to $w$ has the same per-link bounds by Taylor expansion. The total squared action-coordinate error is $\widetilde O(m V b/N^4)$. The squared norm of the original action coordinates is only $\widetilde O(V)$, by the competitor with zero interior. Cauchy–Schwarz gives
$$
 (u,L_{m,\rm open}u)\le (a,L_{m,\rm open}a)+
      \widetilde O\!\left(V\sqrt{mb}/N^2+mVb/N^4\right).           \tag{3}
$$
This use of the **total** minimum is important. Using a full $V$ on each layer in the cross term would lose a factor $\sqrt m$. Apply (3) separately on both ends in the orbit integration in (11).

Restoring closing edges in the remaining linear factors costs $\widetilde O(V[m/N+m^{-2}])$ in log by rank $O(N^2)$ interlacing as in (13). The scalar cofactor correction uses $\sum_{\Lambda>0}1/\Lambda=O(V)$ on the open spatial box. For the diagonal prices compare $L_m$ on the two curls using the dyadic polynomial argument of (14). At degree $j$ an increment of norm $O(\log(2j)/j)$ is supported within $O(j)$ of the seam, containing $O(V\min(1,j/N))$ links. Here the actual residual $u$ is polylogarithmically bounded. Even the weaker error $\widetilde O(V/\sqrt N)$ suffices. Together these costs are $\widetilde O(E)$. For example $V\sqrt{mb}/N^2\asymp N b^{3/5}$ and $mVb/N^4=O(E)$ since $N^2\ge b^{3/5}$. This proves the upper kernel assertion of (2).

## 4. One long path between arbitrary winding signs

At each endpoint write the reference as $F_i(v)=c_{i,v}\exp(a_i/N)$. Let $\beta_i=0$ for positive winding sign, $\beta_i=\pi$ otherwise. Choose one imaginary unit $I$ and define on the vertex representatives $0\le v_i<N$
$$
 g_v=\exp(-I\textstyle\sum_i \beta_i v_i/N).
$$
Use this as a **physical site gauge**. It sends the pure seam signs to constant commuting links $\exp(I\beta_i/N)$. Its adjoint matrices change by $O(1/N)$ per edge even across the seam. The reference after the gauge is
$$
 F_i(v,t)=\exp(\operatorname{Ad}(g_v)(t a_i)/N)\exp(I\beta_i/N),
                     \quad 0\le t\le1 .
$$
Starting at $t=1$, reduce $t$ to zero, then scale the common commuting angles to zero. Reverse these two operations for the second endpoint. Use $k/4$ ticks on each segment and identity time links. This is a single path of genuine fields on the same torus. In particular we have not flipped the center at either endpoint as a transfer symmetry. The physical kernel permits independent vertex gauges on the two boundary fields.

All link logarithms $A$ of this path are $O(1/N)$. Denote $\sqrt b$ times the imaginary part of each reference face by $c$. The spatial values are $\widetilde O(1/N)$ by the commutator estimate in §2 of the pressure note, which persists on scaling either angle down. The time face on a segment is the product of consecutive spatial references in opposite orientations. It is constant in time on that segment, has scaled size $O(\sqrt b/(Nk))$, and spatial first differences $O(\sqrt b/(N^2k))$ by the adjoint formula. Thus, with $W'=kV$,
$$
 \|c\|^2\le\widetilde O(W'/N^2+bV/(N^2k)).                        \tag{4}
$$

Define the new endpoint residuals $u',v'$ by taking scaled log differences from these new reference links. On the first end
$u'_e=\operatorname{Ad}(g_{\rm tail})u_e+\widetilde O(1/N)$ by smoothness of the logarithm of the product near zero, and likewise on the other end. To compare $L_m$ use the equal-end minimizing path for $u$. Its total action is $\widetilde O(V)$ by the zero-interior trial. Its total squared norm is at most $\widetilde O(mV)$ since the harmonic interpolation in each eigenmode has coefficients between zero and one. Rotate each spatial link along this path by its tail adjoint, constant in time. The curl discrepancy after common face rotation has squared norm $\widetilde O(mV/N^2)$, including the endpoint corrections. The time price is unchanged apart from those corrections. Finally $\|L_k-L_m\|\le C/m$ by the hyperbolic formula. Consequently
$$
 (u',L_k u')\le (u,L_m u)+
       \widetilde O\big(V[\sqrt m/N+m/N^2+1/m]\big).                 \tag{5}
$$
This applies to any combination of winding signs.

## 5. A gauge chart for the long bridge

Write **all** links as $\exp(A+z/\sqrt b)$ in the moving frame, with boundary residuals $u',v'$ fixed. In the free link space let $D_0$ be the spacetime site gradient with zero boundary values at the two end slices, $\Delta_0=D_0^*D_0$. The ordinary linear comparison is on $\mathcal L=\ker D_0^*$. Add the nonnegative regulator
$$
 S_+(z)=S_k(z)+\frac{\mu}{2k}\|\textstyle\sum_t B_t\|^2,\qquad
 \mu=k^{-2}.
$$
Both terms are invariant under adding $D_0 h$. The [linear integral (6)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/periodic.md#the-linear-integral) multiplies $\int_\mathcal L e^{-S_+}$ by $\det(\Delta_0)^{3/2}$. Integrating the temporal sum variable $\xi$ there has precision $(\Delta+\mu I)/k$ and its linear source gives a nonnegative log gain. The remaining scalar recurrences give, after including $H^{e-V}(2\pi)^{-3ke/2}$,
$$
 \mathcal B_k
 \exp\left[-\tfrac12(u',L_k u')-\tfrac12(v',L_k v')
                          -\tfrac1{2k}\|u'-v'\|^2\right]           \tag{6}
$$
as a lower bound. The difference multiplier $\sinh\omega/\sinh(k\omega)$ is at most $1/k$.

The corresponding Gaussian mean $\bar z$ has sup size $\widetilde O(1)$ and $\|D_{\rm curl}\bar z\|^2=\widetilde O(V)$, where $D_{\rm curl}$ now means spacetime curl including the boundary fields. The latter follows by the zero-interior trial. For the former add $\|D_0^*z\|^2/2$ to the action in the full free space. This adds an independent centered gradient, leaving the mean unchanged and bounding variances from above. The spatial equations reduce to harmonic interpolation from bounded endpoints. The temporal mean is the Neumann time inverse with the time-constant mass $\mu$, applied to divergences of the endpoints on the two extreme layers. Its convolution row sum from endpoint links is $O(\log(2k))$: integrate the product of the first spatial heat difference bound $C/\sqrt{1+t}$ and the time kernel bound $C/\sqrt{1+t}$ up to $k^2$, then $C e^{-ct/k^2}/k$ for the time factor. The variance bound on each component is $O(1+k^2/V)$ by the nonzero spatial frequency sum of $1/\Lambda$ and the zero mode bound. Here $k^2/V=O(1)$. Restrict the centered Gaussian coordinates to sup norm $\ell$, losing at most a factor two. Preserve permutation and sign symmetry in the three colors.

**Avoiding a long-wavelength gauge Jacobian loss.** Pin one interior site per four-dimensional cell of side comparable to $L=\lfloor c_0\sqrt N\rfloor$, using a small absolute $c_0$. Partition the free site layers and the three periodic coordinate sets into intervals of lengths $L$ to $2L$. The number of pins is $p=O(kV/N^2)$. These pins are used only to parameterize an integration chart. No physical links are fixed in the final integral.

Let $D_F$ consist of the columns of $D_0$ at unpinned sites. Then
$$
 \|h\|_2\le C L^2\|D_F h\|_2,\qquad
                  ((D_F^*D_F)^{-1})_{ii}\le C .                   \tag{7}
$$
Indeed the open cell has uniformly bounded pairwise effective resistances. The normalized product cosine basis has squared entries at most $C/L^4$, and the nonconstant inverse eigenvalues sum to $O(L^4)$ by four-dimensional shell counting. This bounds each squared value of a function vanishing at the pin by a constant times the cell energy. Summation gives the first claim, and the pointwise variational characterization gives the second.

For pin values $\xi$ in a unit cube per color let $h_\xi$ be their discrete harmonic extension with zero end values and zero Laplacian at every free gauge site. Integrate the links
$$
 \exp(A+(z+D_0 h_\xi)/\sqrt b),\qquad z\in\mathcal L,
$$
and all unpinned interior site gauges with probability Haar. The pin cube can be taken as $[-1/2,1/2]$ per coordinate. The maximum principle bounds the added gradient. It is perpendicular to $D_F$, and both kinds of slice columns are thus perpendicular to $D_F$. At zero background the reference linear volume of the slice and unscaled gradient columns together is $\det(\Delta_0)^{3/2}$. In fact replacing the site coordinates by the harmonic pin extension plus arbitrary unpinned values has determinant one in site space.

The chart is injective on the tube. If two representatives differ by a gauge fixing pins and ends, adjacent gauge values are within $C/N$ since all link logs are $O(1/N)$. Paths to the pins give a sup distance $O(L/N)$ from identity. Write the site logarithm as $h$. The difference of the unscaled link logs is, up to sign, $D_Fh+R$. Locally
$$
 |R_{ij}|\le C\big[(|h_i|+|h_j|)|h_i-h_j|
                          + N^{-1}(|h_i|+|h_j|)\big].
$$
This follows by expanding the gauge action at zero field, using exact cancellation at equal site logs there, then integrating the mixed derivative with respect to the field. By (7), $\|R\|\le C(L/N+L^2/N)\|D_Fh\|$. Choose $c_0$ so the coefficient is below $1/2$. Orthogonality forces $D_Fh=0$ and the pinned boundary then forces $h=0$.

In link log coordinates the derivative of the gauge columns at the identity, apart from their common scaling, is $D_F+J$. At other gauge values use Haar invariance. Each row error is supported on the two incident sites with size $O(1/N)$. Its linear part in the link log is skew in color by the commutator expansion, with remainder $O(N^{-2})$. Project onto the span of $D_F$ to compute the relative determinant. With $M=D_F^*D_F$ the relative matrix is $I+M^{-1/2}D_F^* J M^{-1/2}$. By (7) its perturbation has norm at most $CL^2/N<1/2$ and squared Hilbert–Schmidt norm $O(kV/N^2)$. The trace of the linear color term vanishes. For the remainder apply the diagonal bound of (7) to its Hilbert–Schmidt norm and then multiply by the square root of dimension. This gives trace $O(kV/N^2)$. The log determinant expansion costs the same. The link Haar corrections cost $O(kV/N^2)$. The scaled site factors yield $H$ per unpinned site, leaving a deficit $p\log H$ relative to the unrestricted linear count in (6). All these losses are $\widetilde O(kV/N^2)$.

## 6. Averaging the action on this chart

Use the Gaussian from (6) with the indicated symmetric cutoff and independent uniform pin coordinates. In this paragraph $Z$ denotes the resulting link residual including the harmonic extension. It has mean $\bar z$ and ordinary spacetime curl $\mathcal D Z=\mathcal D z$. Its sup size is polylogarithmic. A prime on a norm or inner product includes half magnetic weights at the ends.

Apply the quaternion expansion (3) of the pressure note **face by face**, with the new background. No Fourier diagonalization of this background is needed. Use the identity $1-\operatorname{Re}U=|\operatorname{Im}U|^2/2+(1-\operatorname{Re}U)^2/2$. The last term costs $\widetilde O(1/b)$ per face in scaled units since the scaled reference chords are bounded and the fields are in the tube. Keeping the two terms linear and quadratic in $Z$ that multiply the ordinary curl gives the upper bound
$$
\begin{split}
 S_{\rm Wilson}-S_+(z)
 \le{}& \langle\mathcal D Z,c\rangle'
   +\langle\mathcal D Z,B_A Z\rangle'
   +b^{-1/2}\langle\mathcal D Z,C(Z,Z)\rangle'\\
 &+\widetilde O\big(W'/N^2+W'/b+bV/(N^2k)\big).
\end{split}                                                       \tag{8}
$$
Here $B_A$ is a finite-incidence matrix of skew color blocks of size $O(1/N)$ and $C$ is the local ordered cross product sum. Squares of the three corrections and products with each other are covered by the last line using (4). The omitted regulator enters with a favorable sign.

There are three cancellations in the expectation of (8).

1. The first term sees just the mean. Spatially it costs $\widetilde O(V\sqrt k/N)$ by (4) and the mean curl bound. In time, sum $\bar z_{t+1}-\bar z_t$ against the fixed electric face on each of the four segments. Only segment endpoints remain. Move $d$ in $d\bar B_t$ to that face by discrete summation by parts. The two costs are $\widetilde O(V\sqrt b/(Nk)+V\sqrt b/N^2)$. Estimating the electric term by the full path norm would be too expensive.
2. The centered quadratic contraction with $B_A$ vanishes. All two-coordinate color covariances are scalar by sign and permutation symmetry. A skew matrix has zero trace. The mean term costs $\widetilde O(V\sqrt k/N)$ by Cauchy–Schwarz.
3. For the cubic, the three-centered-factor contribution vanishes by oddness. Every term with two centered factors contracts the antisymmetric color tensor against equal colors and vanishes as well. The pure mean costs $\widetilde O(V\sqrt{k/b})$ after its coefficient.

The nonzero costs of (8) are all $\widetilde O(E)$. Jensen's inequality lower bounds the integrated exponential by the exponential of minus this mean excess. The chart volume calculation and (5)–(6) now give, on good endpoints,
$$
 T^k(x,y)\ge \mathcal B_k f(x)f(y)\exp[-\widetilde O(E)].           \tag{9}
$$
In particular the correction $\|u'-v'\|^2/(2k)$ in (6) costs only $\widetilde O(V/k)$. No sign condition on an excited eigenfunction was used.

## 7. Comparing normalizations at different durations

The spectral product in §2 gives
$$
 \log(\mathcal B_k/\mathcal B_m)
     =(k-m)\log\rho_N+\widetilde O(V/m^2+1).                       \tag{10}
$$
Indeed the periodic curl has two transverse eigenvalues $\sqrt{\Lambda(p)}$ at each nonzero spatial frequency per color. The factors $1-e^{-2j\omega}$ in the hyperbolic sines yield an error $\widetilde O(1+V/m^3)$ by shell counting. The $V+2$ zero curl directions per color cancel the explicit clock powers up to $O(\ell)$. The mass change in the scalar determinant costs $O(V/m^2+\ell)$ by the inverse eigenvalue sum. This proves (10), with the factor three in $\log\rho_N$ from the three colors.

Apply (P). Only an **upper** bound on $\lambda$ is needed because $k\ge m$. Its accumulated cost is
$$
 \widetilde O\big(kV[N^{-2}+b^{-2/3}]\big)=\widetilde O(E).
$$
Together (9) and (10) give the last assertion of (2) after dividing by $\lambda^k$. If one retained a surface error $O(V/N)$ per tick instead, the term $kN^2$ would exceed $E$ at the upper end of the proposed range.

## 8. Extracting the gap

Write $A\ge1$ for a common $\widetilde O(E)$ log loss in (2). Testing the long lower bound on $g$ gives $\|g\|_2^2\le e^A$. Write $h>0$ for the normalized vacuum and $\psi$ for a real normalized eigenfunction of ratio $q$. If $q^m<0.9$, then $1-q\ge0.1/m$. Otherwise both squared masses outside $\mathcal A$ are at most $2b^{-10}$. The operator with kernel $G$ has norm at most one by pointwise domination by $P^m$. For $v=h,\psi$, on $\mathcal A$ we have
$$
 |G(\mathbf1_\mathcal A v)|\le e^{3A/2}g,\qquad
 \|G(\mathbf1_\mathcal A v)-P^m v\|_2=O(b^{-5}).
$$
On the part where $h>2e^{3A/2}g$, the first inequality and the second for $h$ imply that the norm of $h$ there is $O(b^{-5})$. Applying them to $\psi$ then gives the same conclusion since $q^m\ge0.9$. The remaining set $B$ therefore carries more than $0.99$ of both squared masses. On $B^2$,
$$
 P^k(x,y)\ge \tfrac14 e^{-4A} h(x)h(y).
$$
In the ground-state Dirichlet form of $\psi/h$, restrict both variables to $B$ and use this bound. It yields
$$
 1-q^k\ge \tfrac14 e^{-4A}
  \left[\left(\int_B h^2\right)\left(\int_B\psi^2\right)
                                   -\left(\int_B h\psi\right)^2\right].
$$
The bracket exceeds $0.98$ by orthogonality and Cauchy–Schwarz on the complement. Since $1-q^k\le k(1-q)$, this proves (1) with the stated inputs.

## 9. What is checked

The [script](scripts/wilson_growing_box_gap.py) checks the expenditure of powers in (1) at both endpoints of the interval. Each loss is monomial up to logs, so checking both endpoints suffices. It also checks finite periodic and pinned gradient identities, the moving seam construction and the two-time spectral comparison on small matrices. The [Lean file](UnifiedTheory/Audit/WilsonGrowingBoxGap.lean) proves finite inequalities used in the comparison. Neither implementation validates the rectangle estimate, the nonlinear changes of variables or the full spectral proof. These remain analytic arguments.

~~~sh
python3 -B scripts/wilson_growing_box_gap.py
lake build UnifiedTheory.Audit.WilsonGrowingBoxGap
lake env lean scripts/CheckWilsonGrowingBoxGap.lean
~~~
