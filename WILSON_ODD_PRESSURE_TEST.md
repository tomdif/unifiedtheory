# A gapless odd signal with a finite reference pressure

[Odd test](WILSON_ODD_UPPER.md) · [Earlier pressure obstruction](WILSON_ODD_SHARPNESS.md) · [Information comparison](WILSON_LOCAL_RECORD_UPPER.md) · [Dyadic test](WILSON_DYADIC_TEST.md)

The one-reference pressure bound, local reflection-positive transfers in all four coordinate directions and the odd-record estimates are compatible with a gapless local signal. The example below uses a **compact scalar with a closed integer link field**. Section 8 gives a variant with strictly positive finite transfer kernels and the same limits. Its action differs from the four-dimensional $SU(2)$ Wilson action. It does not answer whether the Wilson dynamics have a positive continuum mass gap.

In this example the massless Gaussian determinant has an exact finite normalization. There is no size-dependent mass regulator and only one species. In physical units the bulk-subtracted log partition is bounded on compact sets of positive rectangular lengths, while
$$
 \begin{aligned}
          p_1(t)&=\frac{\pi^2}{90 t^4},\\
          c(L)&=c_*=\frac1{2\pi^2}
                    \sum_{n\in\mathbb Z^3\setminus\{0\}}|n|^{-4}
                    \simeq0.83753691,\\
          \Delta_j&\longrightarrow\frac{15}{16}c_*>0 .
 \end{aligned}                                                     \tag{1}
$$
Here $p_1$ is the four-volume pressure with one finite period, $c(L)$ is the dimensionless cubic vacuum correction and $\Delta_j$ uses the quadratic clocks of the dyadic test. A bounded real reading odd under all four coordinate reflections has limiting spectral weight asymptotic to a **positive** multiple of $v^{10}$ on $0<E\le v$. This weight comes from the propagating modes. Removing the spatially constant mode from the observable leaves the obstruction intact.

## 1. Local action and the two kinds of winding

Take a periodic four-dimensional rectangular grid of $L_i$ ticks on axis $i$ and $N=\prod_i L_i$ sites. Use $D$ ticks per physical unit and stiffness
$$
                       b=\kappa/D^2,\qquad \kappa>0 .
$$
This is the scalar stiffness in four dimensions. At fixed $D$ use it unchanged on all rectangles. Let $\phi_x\in[0,2\pi)$ have reference measure $d\phi_x/(2\pi)$, and give each positive link an integer $n_e$ with counting measure, reversing its sign on reversal. Use
$$
        Z^{\rm raw}=\int\sum_{dn=0}
           \exp\left[-\frac b2\sum_e ((d\phi)_e+2\pi n_e)^2\right]
                                  \prod_x\frac{d\phi_x}{2\pi}.     \tag{2}
$$
The sum of oriented integers around **each elementary square** must vanish. This local restriction is essential. The unconstrained Villain spin model would permit vortices and would not give the following calculation.

Every closed integer field is uniquely a gradient $d m$ with $m$ pinned to zero at one site, plus one integer $w_i$ on each positive seam in direction $i$. To check this, periodic loops have the same sum on parallel translates by the elementary square constraint. Subtract those periods on the seams. Integrating the remaining field from the pin gives a path-independent integer since elementary squares and the four periods generate the relations on the periodic grid.

Unwrap $\phi_x+2\pi m_x$ at every site except the pin. Subtract the angle at the pin and the affine function $2\pi\sum_i w_i x_i/L_i$, using coordinates with the pin at zero. The remaining real field $\eta$ is periodic, pinned at zero, and
$$
               (d\phi+2\pi n)_{x,i}
                         =(d\eta)_{x,i}+2\pi w_i/L_i .
$$
The two terms are orthogonal in the sum of squares. The pin angle integrates to one, and every other coordinate has measure $d\eta_x/(2\pi)$. Let $\Delta$ denote the positive unscaled lattice Laplacian, and let $\Theta(z)=\sum_{\ell\in\mathbb Z}e^{-z\ell^2}$. Gaussian integration gives
$$
  Z^{\rm raw}
      =(2\pi b)^{-(N-1)/2}\frac{\sqrt N}{\sqrt{\det{}'\Delta}}
                  \prod_{i=0}^3\Theta(2\pi^2 b N/L_i^2).          \tag{3}
$$
Indeed the determinant with one pinned vertex is the product of the nonzero eigenvalues divided by $N$, by the constant normalized null vector and the cofactor formula. Spatial windings persist as sectors of a transfer. Winding in the clock will instead produce a rotor spectrum.

## 2. Positive transfer and reflection

Use any coordinate as time. A full cut consists of the angles and its closed tangential integer cochain. The constraint on time squares says the next spatial cochain differs by the spatial gradient of the intervening temporal integers. Thus the spatial windings must agree. Within a fixed winding sector unwrap the cut by the same construction as above, retaining its overall angle. Its coordinate is a real vector $z$ modulo addition of $2\pi\mathbb Z\mathbf 1$, with constant measure in these coordinates. The two spatial half weights multiply a kinetic kernel
$$
             \sum_{j\in\mathbb Z}
                \exp[-b\|z'-z+2\pi j\mathbf 1\|^2/2] .            \tag{4}
$$
Indeed the differences of the two integer lifts specify the temporal integers up to a single common integer. The affine winding parts cancel. Kernel (4) is a periodized Gaussian convolution, positive as an operator by its nonnegative Fourier multipliers on the quotient. The cut potential after subtracting the affine part is the ordinary spatial gradient square plus a constant winding cost. The kernel therefore factors into a rotor on the constant coordinate and ordinary Gaussian oscillators on the perpendicular modes. The winding sectors form a direct sum. All traces at positive integer clocks are finite by the Gaussian determinant and winding sum. The same construction works in every axis. Coordinate shifts and permutations are symmetries at equal lengths. Conditional on two cuts the two intervening arcs are independent. At opposite cuts reflection interchanges their bridge laws.

The local diagonal transfer also has a reflection factorization at a wall $x_i+x_j=\mathrm{constant}$. For the corresponding two-wall positivity statement use unshifted periods $m(e_i+e_j)$ and $n(e_i-e_j)$ in this plane, and the two coordinate spectator periods. For example the reflection about height zero fixes both walls at heights zero and $m$ modulo these periods. For completeness, only an $ij$ square can have vertices strictly on both sides of the wall. Its two remaining vertices are on the wall. The integer constraint equates the sums along the two paths of length two between those vertices, with a common orientation between the fixed ends. The two paths are reflected images. Write the equality indicator as the sum over an integer of the two indicators that the respective sums equal that integer. All other plaquette constraints and the link costs can be assigned to their own halves, splitting the wall weights equally. Conditioning on the wall variables and the integer sums leaves a product of the two reflected integrals, hence a nonnegative square for a reflected pairing. The same proof works with either diagonal sign on such unshifted periods. On the ordinary equal-sided torus of even side $s$, the diagonal clock instead closes with a transverse shift by $s/2$, as in [the Wilson construction](WILSON_SOURCE_LIMIT.md#3-the-swap-odd-case-with-the-actual-closing-shift). The opposite wall there is not fixed pointwise. We use no assertion of diagonal reflection positivity on that shifted ring.

The transfer on all windings is positive semidefinite but reducible. It does not have a strictly positive kernel between distinct winding sectors. The top eigenvalue belongs to the zero-winding sector, with a unique Gaussian and rotor vacuum. Section 8 removes the finite-cutoff reducibility by allowing nonzero plaquette curls at a small positive weight.

## 3. Exact cancellation of the constant mode

Put
$$
 I_4=\int_{[-\pi,\pi]^4}
         \log\left(4\sum_i\sin^2(k_i/2)\right)\frac{d^4 k}{(2\pi)^4},
 \qquad f_b=-\tfrac12\log(2\pi b)-\tfrac12 I_4 .
$$
This is the infinite-volume bulk log per site in the normalization of (2). In (3) the normalized nonzero-mode log determinant tends to $I_4$ at fixed $b$ as all sides increase. For instance the fraction of nonzero modes with square root of the eigenvalue at most $0<r<1$ is bounded by $N^{-1}[\prod_i(1+C L_i r)-1]\le C' r$, using principal integer frequencies. This gives uniform integrability at zero. The other subextensive logs are $O_b(1+\log N)$ by $\Theta(z)\le1+\sqrt{\pi/z}$.

Write $M=L_0$, $N_s=L_1 L_2 L_3$, and $\lambda$ for an eigenvalue of the spatial Laplacian with periodic multiplicity. Define
$$
             \gamma_\lambda=2\operatorname{arsinh}(\sqrt\lambda/2).
$$
For $\lambda>0$ the product of $\lambda+4\sin^2(\pi j/M)$ over $0\le j<M$ equals $4\sinh^2(M\gamma_\lambda/2)$ by factoring through the $M$th roots of unity. At $\lambda=0$ the product excluding the single zero equals $M^2$. Hence in $Z=e^{-N f_b}Z^{\rm raw}$ the zero spatial frequency leaves the prefactor $\sqrt{2\pi b N_s/M}$. Poisson summation gives **exactly**
$$
   \sqrt{2\pi b N_s/M}\ \Theta(2\pi^2 b N_s/M)
                            =\Theta(M/(2bN_s)).
$$
This cancels the prefactor, before taking any limits. The full result is
$$
 \begin{aligned}
   Z&=e^{(M/D)h_D}
       \Theta\!\left(\frac{M}{2bN_s}\right)
       \prod_{j=1}^3\Theta\!\left(\frac{2\pi^2 b M N_s}{L_j^2}\right)
       \prod_{\lambda>0}(1-e^{-M\gamma_\lambda})^{-1},\\
   h_D&=\frac D2\left(N_s I_4-\sum_\lambda\gamma_\lambda\right).
 \end{aligned}                                                     \tag{5}
$$
In particular one must keep both the pin factor and the temporal winding sum. Dropping a divergent zero-mode integral by hand would not justify these partition identities.

## 4. Uniform reference pressure

Take physical lengths $M/D\to t>0$, $L_j/D\to x_j>0$ and $V=x_1x_2x_3$. We prove
$$
                  h_D\longrightarrow
          h(x)=\frac{V}{2\pi^2}\sum_{n\in\mathbb Z^3\setminus\{0\}}
                         \left(\sum_j x_j^2n_j^2\right)^{-2}.      \tag{6}
$$
All estimates are uniform on compact sets of positive physical lengths.

Let $p_s(k)$ be the one-dimensional heat kernel for the unscaled nearest-neighbor Laplacian on $\mathbb Z$ and $H(s)=\sum_\lambda e^{-s\lambda}$. The one-dimensional integral of $\log(\lambda+2-2\cos\theta)$ against normalized angular measure equals $\gamma_\lambda$ by the same factorization, also at zero by integrability. Subtract the two log integrals in (5) via the exponential representation of the logarithm. This gives
$$
      h_D=\frac D2\int_0^\infty p_s(0)
                      [H(s)-N_s p_s(0)^3]\,\frac{ds}{s}\ge0 .      \tag{7}
$$
The bracket equals $N_s\sum_{n\ne0}\prod_j p_s(L_j n_j)$ by periodization. The integral is convergent at infinity since $p_s(0)=O(s^{-1/2})$, and the small-time bound below justifies the subtraction there.

Set $s=D^2u$. For fixed $u>0$ the limiting values are
$$
 D p_{D^2u}(0)\to(4\pi u)^{-1/2},\quad
 H(D^2u)\to\sum_{n\in\mathbb Z^3}
                e^{-4\pi^2u\sum_j n_j^2/x_j^2}.
$$
These follow by Fourier integration and the discrete eigenvalues, dominated by Gaussian bounds using $\sin z\ge2z/\pi$ on $[0,\pi/2]$. For $u\ge1$ the bracket is bounded and $D p_s(0)\le C/\sqrt u$. For $1\le s\le D^2$ use
$$
     p_s(k)\le C s^{-1/2}\exp[-c\min(k^2/s,|k|)].
$$
To verify it, shift the Fourier contour by imaginary distance $\eta=\min(1,|k|/(4s))$ in the decreasing direction. The cost is $\exp[-|k|\eta+2s(\cosh\eta-1)]$, with the remaining integral at most $C/\sqrt s$. Since $L_j\ge c D$ and $D\ge1/\sqrt u$ in this range, the bracket is at most $C u^{-3/2}e^{-c'/\sqrt u}$ after summation. Finally for $0<s<1$ reaching a nonzero period requires at least $l=\min_j L_j$ jumps of the three-dimensional walk of rate six. The bracket is at most $N_s(6e s/l)^l$ for large $l$, by the Poisson tail. The contribution to (7) tends to zero.

Dominated convergence and Gaussian Poisson summation in the three spatial lengths now give
$$
     h(x)=\frac{V}{2(4\pi)^2}\sum_{n\ne0}\int_0^\infty
                    e^{-\sum_j x_j^2 n_j^2/(4u)}\,\frac{du}{u^3}.
$$
The integral is $16/(\sum_j x_j^2n_j^2)^2$, proving (6).

In (5) the nonzero lattice frequencies satisfy $M\gamma_\lambda\ge c|n|$ for principal frequency indices $n\ne0$ on these shapes. The three spatial winding factors and rotor converge directly. Thus
$$
 \boxed{\displaystyle
  Z(t,x)= e^{t h(x)}
       \Theta\!\left(\frac{t}{2\kappa V}\right)
       \prod_{j=1}^3\Theta\!\left(\frac{2\pi^2\kappa t V}{x_j^2}\right)
       \prod_{n\ne0}
          \left(1-e^{-2\pi t\sqrt{\sum_j n_j^2/x_j^2}}\right)^{-1}.} \tag{8}
$$
This proves the analogue of [the one-reference hypothesis A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md) on every fixed positive box. The same scalar coefficient was used for all cutoff comparisons. Every time reading has positive integer multiplicities, with a finite thermal trace at every positive time. The four-axis symmetry follows from (3) and the same bulk subtraction.

## 5. Physical pressures and the dyadic diagnostic

The pressure with clock sent to infinity is $h(x)/V$. Sending two of those three spatial lengths to infinity leaves just the one-dimensional sum $2\zeta(4)/(2\pi^2 t^4)$ for the retained side $t$, by dominated convergence in (6). This gives $p_1$ in (1). The cubic correction $L h(L,L,L)$ is the stated $c_*$. On equal sides the rotor gives
$$
       \Theta(1/(2\kappa L^2))\sim \sqrt{2\pi\kappa}\,L .
$$
The winding factors tend to one and the oscillator product is constant on these shapes. The equal-side trace consequently grows linearly at large physical $L$, consistent with finite pressure at every fixed size.

For $L_j=2^j L_0,\ m_j=(j+1)^2$, the rotor in $Z(m_j L_j,L_j,L_j,L_j)$ contributes $O(\log L_j)$ to the log, and the other nonvacuum terms are bounded. Hence $B_j=m_j^{-1}\log Z(m_j L_j,L_j,L_j,L_j)\to c_*$. The common bulk cancels in $\Delta_j=B_j-B_{j+1}/16$, proving (1). The rotor alone has an excitation of energy $1/(2\kappa L^3)$. The following test also detects a gapless sector independent of it.

## 6. A bounded local reading odd in all four directions

Take a smooth, even nonnegative bump $\varphi$ supported strictly inside $(-a/2,a/2)$ with integral one. Set $g(y)=\prod_{j=0}^3\varphi'(y_j)$. For each nonwrapping cube integrate the real link field $d\phi+2\pi n$ along paths inside the cube from its center to get a primitive $\Phi_x$. It is independent of the path by the closedness constraint. Use
$$
              F_D=\sin\!\left(D^{-4}\sum_x g(x/D)\Phi_x\right)
$$
with centered integer coordinates on the cube. The grid weights annihilate every affine function exactly by oddness in the independent coordinates. The arbitrary additive constant, the compact global angle and all harmonic slopes therefore disappear. Reflection in any of the four central coordinate planes negates this mark. It is a bounded local observable of the fields in (2), even though an unwrapping of the whole torus was used to evaluate the partition.

For zero-sum weights the pinned Gaussian has the same covariance as the inverse of $\Delta$ on the orthogonal complement of constants divided by $b$. This follows by subtracting the pin from the mean-zero Gaussian. At fixed physical volume the smeared covariance therefore has multiplier
$$
           \frac{1}{\kappa\, 4D^2\sum_j\sin^2(k_j/(2D))}
$$
in the Fourier sum with normalization by the physical four-volume and the zero term omitted. For smooth smearings on a fixed box their discrete Fourier coefficients have uniform inverse-power tails by repeated summation by parts. The denominator has a uniform quadratic lower bound in principal frequencies. In the mesh limit and then the large-volume limit this gives the massless covariance $1/(\kappa|k|^2)$ with the usual Fourier measure $d^4k/(2\pi)^4$. The singularity is integrable in four dimensions. Joint smeared laws are Gaussian before the sine is applied, so the limiting reflected correlations follow as well.

In a chosen time reading write $r=|p|$ and let $V_g$ denote the limiting variance of the linear smearing. The positive reflected measure of that smearing is
$$
 d\zeta=\frac{e^{-ar}}{2\kappa(2\pi)^3 r}
       \left|\int e^{ru}\varphi'(u)\,du\right|^2
       \prod_{j=1}^3|\widehat{\varphi'}(p_j)|^2\,d^3p,\qquad E=r.
$$
This is the time Fourier integral of the massless covariance across the reflection plane, with the two centers a distance $a$ apart at zero gap. The sine measure is $e^{-V_g}\sum_{\ell\ge0}\zeta^{*(2\ell+1)}/(2\ell+1)!$ by the Gaussian sine correlation, with convolution adding energies and momenta. In particular the ordinary relativistic momentum cone holds for the signal. Each derivative gives a squared factor $r^2$ or $p_j^2$ to leading order at zero. Since $\int_{S^2}\omega_1^2\omega_2^2\omega_3^2\,d\omega=4\pi/105$,
$$
       \boxed{\displaystyle
        \nu_F\{0<E\le v\}\sim
            \frac{e^{-V_g}}{4200\pi^2\kappa}\,v^{10}.}             \tag{9}
$$
Indeed the radial integral is $\int_0^v r^9\,dr$, and each higher convolution on that band costs at most the corresponding power of the linear band mass. The sign is positive at every sufficiently small energy scale. The inverse fourth moment and the unweighted block and timing budgets are finite. The [exponential block test](WILSON_ODD_UPPER.md#6-an-ordinary-block-test-with-a-fixed-budget) fails at every positive rate. The limiting zero-sum Gaussian sector has clustering for fixed smearings by decay of Fourier transforms of integrable densities. No ergodicity claim about the global compact angle is needed.

## 7. What the entropy subtraction leaves

Take a physical cube of side $P$ and first a fixed $q>0$ with $2(q+1)<P$. Use the long period $P$ and comparison period $2q$, keeping all three spatial sides equal to $P$. Denote by $Y(2q)$ the log trace in Perron units, $I_q$ the mutual information of the long-ring cuts at $0,q$, and $D_q^{\rm KL}$ the divergence of their joint law against that on the short ring. Use mesh limits first. Then
$$
 \begin{aligned}
    \lim_{P\to\infty} P^{-3}Y(2q)&=\frac{\pi^2}{720q^3},\\
    \lim_{P\to\infty} P^{-3}I_q
         =\lim_{P\to\infty} P^{-3}D_q^{\rm KL}
                               &=\frac{\pi^2}{1440q^3},\\
    \lim_{P\to\infty} P^{-3}I(X_0;X_q\mid X_{q+1})
                  &=\frac{\pi^2}{1440}
                       [q^{-3}-(q+1)^{-3}].                      \tag{10}
 \end{aligned}
$$
Here is a check of the zero and winding contributions. The invertible cut coordinates used in (4) split each finite experiment into spatial winding, rotor and independent real oscillators. The spatial windings are shared exactly by both cuts. Their long-ring entropy is exponentially small in $P^2$ up to a polynomial factor, and the relative entropy against the short law is bounded by $3\log\Theta(4\pi^2\kappa qP)$ by dropping the negative energy term and the long normalization. Their conditional increment is zero. The rotor is strictly positive, and its Perron log trace at clock $t$ is $\log\Theta(t/(2\kappa P^3))$. Each of its pair information and divergence is $O_q(\log P)$ by [the positive-ring identity (1)](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip). Its conditional increment has the same upper order by [the one-step comparison (6)](WILSON_RECORD_UPPER.md#3-upper-bound-for-the-actual-one-step-increments). These identities are applied separately to the positive factors, avoiding any strict-positivity assumption across winding sectors.

Each nonzero mode has oscillator frequency $D\gamma_\lambda\to2\pi |n|/P$ and Gaussian transition correlation $e^{-tD\gamma_\lambda}$ at grid times. This follows by inverting the temporal quadratic form, whose characteristic roots are $e^{\pm\gamma_\lambda}$. The Gaussian ring calculation in [the local information test, §6](WILSON_LOCAL_RECORD_UPPER.md#6-what-the-full-entropy-subtraction-can-leave) thus applies with zero spatial frequency omitted. At fixed $P$, the positive-clock tails are exponentially summable uniformly in the mesh by the frequency lower bound in §4. In the volume limit the integral of $-\log(1-e^{-2q|p|})$ against $d^3p/(2\pi)^3$ is $\pi^2/(720q^3)$. Expanding the logarithm gives this value by the radial integral and $\zeta(4)=\pi^4/90$. The omitted zero point does not affect convergence since shells of radius $r$ above the grid cost $O_q(r^3(1+|\log r|))$ at small $r$.

For each oscillator the pair information is half its log thermal trace at $2q$ up to the long-clock corrections in that calculation. These corrections sum to $O(1)$ over nonzero modes, since $P$ times their frequencies are $2\pi|n|$. The positive-ring identity gives the same extensive leading term for the divergence. The reverse conditional increment is bounded by half the log trace at $2P-2q-2$ and is also $O(1)$ after summing over those modes. The chain rule gives the last line of (10). Thus the subtraction retains a gapless polynomial signal even in an example with the fixed reference bound and no infrared mass adjustment.

## 8. A strictly positive finite transfer with the same limits

The following modification shows that finite-cutoff reducibility is unnecessary for the example. Sum over **all** integer link fields in (2) and multiply the integrand by
$$
          \prod_p h_\delta((dn)_p),\qquad
               h_\delta(j)=1_{\{j=0\}}+\delta,\qquad \delta=D^{-8}.
                                                                    \tag{11}
$$
Use the same $\delta$ on every box at this mesh. Every finite configuration now has positive weight. We prove that (1), (8), (9) and the ordered rates (10) survive this change.

**Transfer.** At a cut write $(\phi,n)$ for its angles and arbitrary spatial integer links. In the following kernel $d_s$ is the spatial gradient. Between the two positive spatial half factors the step is
$$
 \sum_{j\in\mathbb Z^{N_s}} e^{-b\|\phi'-\phi+2\pi j\|^2/2}
            \prod_{e\ {\rm spatial}} h_\delta((n'-n-d_sj)_e).       \tag{12}
$$
This is strictly positive pointwise. It is positive semidefinite as well. On $\mathbb R^{N_s}\times\mathbb Z^{3N_s}$ the Gaussian times the product of $h_\delta$ is a positive definite function, since both the equality kernel and the constant kernel are positive semidefinite. Formula (12) periodizes it by the subgroup $(2\pi j,-d_sj)$. To see positivity directly, repeat any finite test configuration at all subgroup translates in an integer cube, test the original positive kernel and divide by the cube cardinality. Each fixed difference of translates has limiting relative multiplicity one. The Gaussian ensures absolute convergence, giving (12) in the limit. Multiplication by the two half factors preserves positivity. Their spatial Gaussian costs make the kernel Hilbert–Schmidt and the finite transfer compact. The positive top eigenfunction is unique by strict positivity. The unshifted diagonal reflection argument of §2 also survives since an equality indicator plus a positive constant has the same reflected-square decomposition with one extra constant term.

**Uniform pressure comparison.** Let $Z[r]$ denote (2) with $dn=r$ prescribed and without the factors (11), so $Z[0]=Z^{\rm raw}$. For any realizable $r$, choose one integer solution and decompose it over the reals as a gradient, a constant field and an orthogonal remainder $u$. The real closed fields are precisely the gradients plus the constants by the period argument of §1. Hence $du=r$ and $\|r\|^2\le24\|u\|^2$ by the four edges per square and six squares per edge. All integer solutions differ from the chosen one by the closed fields already summed in (3). After unwrapping, the prescribed gradient translates the real pinned integral, the constants shift the four winding sums, and $u$ contributes a factor $e^{-2\pi^2 b\|u\|^2}$. A shifted Gaussian integer sum is at most the unshifted one by Poisson summation and positivity of its Fourier coefficients. Therefore, with $c=\pi^2/12$,
$$
   Z[r]\le Z[0]e^{-c b\|r\|^2},\qquad
   (1+\delta)^{6N}\le\frac{Z^{\rm raw}_\delta}{Z[0]}
               \le [1+\delta\Theta(cb)]^{6N}.                    \tag{13}
$$
For the upper bound sum independently over all integer square values, dropping the realizability condition.

At fixed $D$ the modified bulk exists. To see this, sum the one-link Gaussian in the integer variable at fixed endpoint angles, retaining its finite positive periodized sum as a link factor. Generate the conditional integer by a private uniform variable per edge. The resulting model on independent site angles and edge uniforms has bounded finite-range log interactions at each fixed $D$. Deleting interactions across a tiling into boxes changes the log per site by at most a constant at this $D$ times the boundary fraction. Increasing the box side gives existence by the usual upper and lower tiling comparison.

By (13) the change of bulk per site is at most $6\delta\Theta(cb)=O_\kappa(D\delta)$. The change of the bulk-subtracted log on a fixed physical box is $O(D^5\delta)=o(1)$. The same comparison after sending the clock to infinity at fixed spatial grid shows that the change in log Perron value per tick is at most $6 N_s\delta\Theta(cb)$. Thus fixed physical Perron-normalized log traces have the same limits too.

At each fixed physical box the probability of any nonzero curl is at most $6N\delta\Theta(cb)$ by (13) and the contribution of the closed sector. Conditional on all curls vanishing the law is exactly (2). This proves convergence in total variation to the closed experiment at the same mesh. Use the reading of §6 on cubes with all internal curls zero, and output zero otherwise. This is still local and odd. Its bounded reflected correlations therefore have the same limits. In particular (9) survives, as does the exponential obstruction.

**Information.** Total variation by itself need not control entropies of full continuous cuts. Instead project each cut onto a fixed finite list of nonconstant spatial oscillators of §7. On a cut with closed spatial field use the same unwrapping with its known harmonic part removed, and normalize each real oscillator by its infinite-line standard deviation. On other cuts set this output to zero. These are common measurable channels in the long and short experiments. By (13) and the Gaussian formulas their joint laws at fixed $P,q$ converge to the corresponding finite oscillator laws. Lower semicontinuity of relative entropy under weak convergence gives lower bounds for the full pair information and strip divergence by those finite oscillator quantities. This follows as well by testing the relative entropy variational formula against bounded continuous functions. Enlarge the finite lists and then take $P\to\infty$. The lower bounds for **each** density reach $\pi^2/(1440q^3)$ by §7.

The positive-ring identity bounds the sum by $Y(2q)+2[Y(P-q)-Y(P)]$ on the modified model. The trace limits just proved and (8) give the matching upper density $\pi^2/(720q^3)$, so both individual limits follow. For the conditional increment one can directly bound the reverse term. In the notation $H_j=\mathbb E_P\log K_j(X_0,X_j)$ for the Perron-normalized step powers, with time arguments converted to ticks,
$$
 I(X_0;X_{q+1}\mid X_q)
         =H_{P-q-1}+H_P-H_{P-q}-H_{P-1}
         \le Y(P-q-1)-Y(P).
$$
Indeed $H_j\ge H_P$ by the Perron transition comparison, and the upper bound on $H_{P-q-1}-H_P$ is the same comparison as in [the positive-ring identity](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip). These finite expectations exist since the half weights have Gaussian tails in the integers and (12) has both an upper bound and a positive lower bound at fixed cutoff and size. The last log difference divided by $P^3$ vanishes in the ordered limits by (8). The chain rule proves the last line of (10). These arguments sandwich the ordered lower and upper limits without assuming convergence of the full entropies at every intermediate volume.

## 9. Scope and replay

The [earlier odd sharpness example](WILSON_ODD_SHARPNESS.md) permits arbitrary slow extra factors in the quartic tail by adding light species. Its fixed-reference trace diverges. The present one-species example supplies the reference bound and a tenth-power odd tail. It does not assert sharpness of the fourth power under that additional bound. It shows that any argument for a positive Wilson mass must use more than the listed pressure, positivity and odd-signal properties. The scalar stiffness, integer links and local curl penalty in (11) are choices specific to this comparison. The limiting closed sectors persist even in the version with strictly positive finite transfers.

Run `python3 -B scripts/wilson_odd_pressure_test.py` to reproduce [the numerical record](data/wilson_odd_pressure_test.json). The [script](scripts/wilson_odd_pressure_test.py) checks the integer lift and 2,160 square constraints exactly, and tests the orthogonal decomposition and curl bound for three nonclosed fields by rational arithmetic. It compares the determinant and transfer formulas for all four clocks at three stiffnesses in high-precision arithmetic, checks the angular coefficient and samples (6) at four mesh sizes. The samples are a numerical check on the explicit comparison model, with no Wilson gap inferred.
