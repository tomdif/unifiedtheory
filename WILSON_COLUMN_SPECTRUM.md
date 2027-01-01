# Matching area exponents for the first short-circle electric energy

25 December 2026 AST · Proof for review · [Column pressure](WILSON_COLUMN_PRESSURE.md) · [One-sided spectral bound](WILSON_COLUMN_DOMAINS.md) · [Slice extension](WILSON_COLUMN_EXTENSION.md) · [Planar gauge estimate](WILSON_PLANAR_GAUGE.md)

## 1. Claim and its limitations

Consider ordinary four-dimensional $SU(2)$ Wilson theory with probability Haar and face cost $b(1-\Re U_p)$, where $\Re$ is the real part of a unit quaternion. Use the spatial torus $m\times N\times N$ and the positive time transfer, divided by its vacuum eigenvalue. Let $z$ be the center flip on compact closing links of the $m$ direction. Denote by $E_-$ the lowest energy odd under $z$ with no further restriction, and by $E_{100}$ the lowest such energy also even under the other two flips. Energies are negative logs in time ticks.

Put
$$
 \begin{gathered}
      2\le m\le b^{1/10000},\qquad
      n=\lceil b^{1/20}\rceil,\qquad r=n\lceil m\sqrt b/n\rceil,\qquad
      N=s r,\quad s\ge4\text{ even},\\
      \omega(k)=2\operatorname{arsinh}\!\left(\sqrt{\sum_i\sin^2(k_i/2)}\right),\\
      V_m(u)=2\int_{[0,\pi]^3}
        \log\left(1+\frac{\sin^2 u}{\sinh^2(m\omega(k)/2)}\right)
                                            \frac{d^3k}{\pi^3},\qquad
      D=\tau_m N^2,\qquad \tau_m=\sqrt{2b/m}\int_0^\pi\sqrt{V_m(u)}\,du .
 \end{gathered}                                                        \tag{1}
$$

**Theorem for review.** Uniformly over (1) as $b\to\infty$,
$$
             \boxed{\displaystyle
                  \log(1/E_-)\sim D,\qquad \log(1/E_{100})\sim D .}      \tag{2}
$$
In particular, on sequences with $m\to\infty$ in that range,
$$
        \lim\frac{m^2}{\sqrt b\,N^2}\log(1/E_{100})
                                   =\frac{\pi^2}{3}\sqrt{\frac23}.      \tag{3}
$$
The same limit holds for $E_-$. This is a weak-coupling limit with one short periodic direction. There is no upper bound on $s$, which is important for the transverse area assertion. Fixed $m$ is also allowed in (2). The range for growing $m$ is very restrictive and gives no identified numerical onset at moderate couplings. Equation (2) does not assert equality of finite-volume energies or identify the prefactor. It concerns a global electric sector. It supplies neither the neutral-sector mass nor a four-dimensional continuum gap.

The estimate $E_-\le E_{100}\le e^{-(1-o(1))D}$ was proved in [the domain argument](WILSON_COLUMN_DOMAINS.md). The coefficient limit in (3) is evaluated in [the pressure proof](WILSON_COLUMN_PRESSURE.md#8-continuum-value-of-the-coefficient-and-checks). We prove $E_-\ge e^{-(1+o(1))D}$. The only earlier inputs needed for this direction are the free-column calculation and the deterministic extension. In particular no assumption on a multiscale flow is used.

## 2. The normalized operator and its potentially slow states

Use the real symmetric raw kernel $T(U,V)$ on the full spatial probability Haar space. It integrates all temporal links of one step, uses half the spatial action at each end and the full action on the time faces. It is pointwise positive and at most one. Its operator is positive semidefinite by the Gaussian form of the kinetic kernel and the commuting site-gauge projection. The nonzero spectrum lies in the gauge-invariant space. Write $\rho=\|T\|\le1$ and $K=T/\rho$. It commutes with $z$. All integral kernels below use these raw Haar coordinates, including any spectator gauge variables.

On a spatial slice put $X_p=b(1-\Re U_p)$, $\ell=\log(2+b)$, $\delta=b^{-3/100}$, and let $\theta_x$ be its compact winding angle at a transverse site $x$. Use the admissible set $\mathcal G$ of [the extension](WILSON_COLUMN_EXTENSION.md#1-data-and-cost),
$$
        \frac1{N^2}\sum_x\sin^2\theta_x\le\delta,\qquad
        \frac1{N^2}\sum_{p\ {\rm spatial}}X_p\mathbf1_{X_p>\ell^2}\le\delta .
$$
Here and below $\sum_x$ on a spatial slice runs over the $N^2$ columns. We claim that every unit eigenfunction $f$ of $K$ with eigenvalue $\lambda\ge1/2$ satisfies
$$
                         \int_{\mathcal G}|f|^2\,dU\ge1/2               \tag{4}
$$
for all sufficiently large $b$. This uses a pressure estimate, without comparing $f$ pointwise to the Perron function.

In the notation of the pressure proof let $Q$ be a free spatial $n^3$-site cube in the directions perpendicular to the compact axis, $E_Q$ its edge count, $c_b=(2\pi/b)^{3/2}/(2\pi^2)$, and $F_Q(1)$ the determinant factor of (6) there. Set
$$
        p_b=n^{-3}\log(c_b^{m E_Q}F_Q(1)),\qquad
        L(U)=\sum_x V_m(\theta_x)
             +\alpha\sum_{p\ {\rm spatial}} X_p\mathbf1_{X_p>\ell^2},
                    \qquad \alpha=1/16 .
$$
We use the following estimates, justified in §3,
$$
 \begin{split}
         |\log\rho-N^2 p_b|&\le C b^{-0.04} N^2/m^3,\\
         \log\|e^{L/2} K e^{L/2}\|&\le C b^{-0.04} N^2/m^3 .             \tag{5}
 \end{split}
$$
Indeed the positive operator inequality $K\ge\lambda |f\rangle\langle f|$ gives
$\lambda\int e^{L(U)} |f(U)|^2\,dU\le\|e^{L/2}K e^{L/2}\|$. On the complement of $\mathcal G$ we have $L\ge c\delta N^2/m^3$ by $V_m(u)\ge c m^{-3}\sin^2 u$. This proves (4), since $b^{-0.04}=o(\delta)$ and $N^2/m^3\ge b/m$.

## 3. Rates of error in the pressure and a tail insertion

Take a periodic time length $P$ an even multiple of $n$ and tile the $N\times N\times P$ transverse directions by the $n$-cubes. In the range of (1), the errors per cube in (9) and (11) of [the column pressure proof](WILSON_COLUMN_PRESSURE.md#5-uniform-gaussian-comparison-on-a-cell), with $J=0$, are $O(b^{-0.04} n^3/m^3)$. To see the rate, write $M=m n^3$ and $r_b=C n\sqrt{M/b}\,\ell$ as there. The surface error in units $n^3/m^3$ is $O(m^4\ell/n)$, the Taylor and measure errors are $O(b m^4 r_b^3+m^4 r_b^2+r_b)$. They obey the specified bound by (1).

For the Riemann error in (7) there one may use $O(m/n)$ in these same units. For clarity, let $h=\pi m/n$ be the mesh after rescaling the three frequencies. In the rescaled ball of radius one the logarithm is bounded by $C\log(2/|y|)$ and its gradient by $C/|y|$, uniformly in the angle. Outside, both have exponential envelopes $C e^{-c|y|}$. This follows by differentiation, using $m\omega(y/m)\asymp |y|$ and the bounded derivative of $\omega$ away from zero. Cells within two mesh diagonals of zero cost $O(h^3\log(2/h))$ including the omitted zero. Sum the pointwise gradient bound times the diameter on the other cells using spherical shells. The cells on coordinate planes with altered multiplicity cost at most $C h$ by the two-dimensional sums with these envelopes. This proves the rate.

For the tail insertion distribute the action tilt by averaging over shifts as in §7 of the pressure proof. Only spatial faces internal to each free cell are used on a shift. Divide their inserted coefficient by the fraction of shifts retaining the face. This fraction is at least $(1-1/n)^2$. Convexity of log moments permits the resulting upper bound. For large $b$ every inserted coefficient is at most $1/8$. The site potential is inserted unchanged. In a free cell the discarded high-action region is still negligible by the same action cutoff $b S_Q>M\ell^2$ as there, since the inserted tails use at most one eighth of the action and the site potential is bounded by $C n^3/m^3$.

On the remaining region use for each affected face the bound
$$
       e^{(1/8)X\mathbf1_{X>\ell^2}}
                     \le 1+e^{-\ell^2/8}e^{X/4}.
$$
Expand the product over subsets. For any subset the Taylor error of all the selected face energies is bounded by the same $C b M r_b^3$. Under the normalized Gaussian at fixed $g$, the full vector of linearized plaquette rows multiplied by $\sqrt b$ has covariance an orthogonal projection. In matrix notation the curl on free variables is $C_g$, the positive quadratic matrix is $C_g^* C_g$ by (5) of the pressure proof, and the covariance is $C_g(C_g^* C_g)^{-1} C_g^*$. Thus any $j$ selected faces cost at most $(1-1/4)^{-3j/2}$ in the Gaussian moment, since $X$ becomes half the squared three-row length. The subset sum costs at most $\exp(C M e^{-\ell^2/8})$. The site potential cancels the root determinant loss as in (9) there. This proves an upper bound $p_b+O(b^{-0.04}/m^3)$ per transverse site for the raw integral with $L$ inserted on every time slice, after deleting intercell action terms and using the shift average. The lower bound without insertions is the gluing estimate (11) there. The same upper bound without insertions is immediate.

These periodic integrals are traces of powers of $T$ and $e^{L/2}T e^{L/2}$. Both are positive semidefinite Hilbert–Schmidt operators on each finite lattice. Taking $P$th roots as $P\to\infty$ along these multiples proves (5). There is no comparison to a spatial thermodynamic limit in this step.

## 4. A time profile for a single center change

For every fixed $\varepsilon>0$ choose a deterministic sequence $0=\phi_0,\ldots,\phi_{l+1}=\pi$, with $l$ a multiple of $n$, $l\asymp_\varepsilon m\sqrt b$, satisfying
$$
 \begin{split}
      \sum_{j=0}^{l}\frac b{2m}(\phi_{j+1}-\phi_j)^2
                       +\sum_{j=1}^{l} V_m(\phi_j)&\le(1+\varepsilon)\tau_m,\\
      |\phi_{j+1}-\phi_j|&\le C_\varepsilon/(m\sqrt b).
 \end{split}                                                         \tag{6}
$$
For a proof put $v=m^3 V_m$, which is uniformly bounded and Lipschitz. Traverse $[0,\pi]$ with speed $\sqrt{2(v+\xi)}$ in the continuous time variable $u=j/(m\sqrt b)$. The time required is bounded above and away from zero for fixed $\xi>0$. The integral of $\dot\phi^2/2+v(\phi)$ is at most $\int_0^\pi\sqrt{2(v+\xi)}\,d\phi$, which is within $C\sqrt\xi$ of $\int_0^\pi\sqrt{2v}\,d\phi$. The latter is uniformly bounded below. Choose $\xi$ sufficiently small and continue at the endpoint to fit the grid and the divisibility requirement. Sampling costs at most the continuous kinetic integral by Cauchy–Schwarz, and the potential Riemann error is $o(1)$ by uniform Lipschitz control for this fixed choice. Multiplication by $\sqrt b/m^2$ proves (6).

For any $\psi$ produced in the extension put on each time slice $j$ the spatial background $C_{\psi+\phi_j}$, with all time links identity. Its sum of true Wilson costs $S_b^{\rm bg}$, counting endpoint spatial terms in full if desired, satisfies
$$
         S_b^{\rm bg}+\sum_{j=1}^l\sum_x V_m(\psi_x+\phi_j)
                            \le (1+\varepsilon)D+o(D),                \tag{7}
$$
where the sum uses all transverse spatial sites $x$ and $j=1,\ldots,l$, and $V_m$ is extended periodically. Indeed its time faces cost at most the kinetic part of (6) times $N^2$ by $1-\cos u\le u^2/2$. Its spatial action is at most $C b(l+2)N^2\langle|\nabla\psi|^2\rangle/m$, which is $o(D)$ by (2) of the extension, where $\langle\cdot\rangle$ is a sum divided by $N^2$. The potential is unchanged under adding either $0$ or $\pi$ and the remaining fraction is at most $C\delta$. Their excess cost is at most $C \delta l N^2/m^3=o(D)$.

## 5. Integrating around the inserted background

We prove the pointwise lower bound
$$
 \log T^{l+1}(C_\psi,C_{\psi+\pi})
    \ \ge\ l N^2 p_b-S_b^{\rm bg}
                     -\sum_{j=1}^{l}\sum_x V_m(\psi_x+\phi_j)-o(D).    \tag{8}
$$
The $o(D)$ here is uniform for the extension data. The contribution $lN^2 p_b$ is needed. A small independent Haar ball on every link throughout this interval would be too expensive.

Tile the internal transverse sites $(x,j)$, $1\le j\le l$, into $n$-cubes $Q$. Each cube contains the entire compact circle at every one of its sites. Write $\theta^0_{x,j}=\psi_x+\phi_j$ as a real lift. In each cube put $\theta_Q^0$ equal to its mean and $d_Q=\max_{(x,j)\in Q}|\theta^0_{x,j}-\theta_Q^0|$. For the average over cubes the elementary box Poincaré inequality gives
$$
       \operatorname{av}_Q\,d_Q^2
          \le C n^5\big(\langle|\nabla\psi|^2\rangle+
                              C_\varepsilon/(m^2 b)\big).              \tag{9}
$$
Indeed replace the squared maximum by the sum of squared deviations per cube, use the $C n^2$ box inequality and divide by the number of cubes. The time gradient is bounded by (6). In particular $\operatorname{av}_Q d_Q\le C_\varepsilon n^{5/2}m\ell/\sqrt b$. This concerns an average, with no assertion that all cells have small oscillation.

In a cell use the tree of [the pressure proof](WILSON_COLUMN_PRESSURE.md#2-a-free-spatial-cell-and-its-tree-variables), with the short circle as its periodic direction. Put the tree links at their **actual background values** by site gauges fixed at the root. This works by the same triangular Haar change of variables as setting them to identity. The remaining links have independent Haar before inserting the energy. Parametrize them by $e^{Y_e}U^{\rm bg}_e$ and keep the root closing link within chord $b^{-3}$ of its background value. Temporarily set this last variation to zero in estimating the action. This costs at most $C b^{-2}$ per cell by the Lipschitz bound on the finitely many affected faces. Restoring its small ball costs $O(\ell)$ in negative log measure.

For the $m E_Q$ other variables use the Gaussian given by the quadratic form at the **constant** field with every compact link $\exp(\theta_Q^0 a/m)$ and every transverse link identity. A fixed layer-only frame change sends its tree to identity and its closing links to $g_Q=\exp(\theta_Q^0 a)$. It conjugates each infinitesimal left variable by an isometry, so the Gaussian integral is exactly $c_b^{m E_Q} F_Q(g_Q)$, by (5)–(6) of the pressure proof. Though the true background varies, the tangent coordinates on the free links are indexed identically, with zero variation on the tree and the root closing link.

Restrict this centered Gaussian to $b Q_{g_Q}\le C M$ and to norm at most $b^{-2}$ on the variables touching the cell boundary. The restriction is symmetric under $Y\mapsto -Y$ and costs at most $C m n^2\ell$ in negative log measure. Here are details for general $g_Q$. In the frame with identity tree the spatial $B_0$ variables are bounded by $C n\sqrt{Q_{g_Q}}$ using the tree and the spatial curl. The other $B_j$ are bounded by adding their electric increments. On the spatial tree $B_0=0$. The wrap equation of (5) there bounds each tree difference of $h$ by the sum of the $m$ electric rows along that edge, including the wrap row. Along a tree path their number is at most $3 n m$, proving the same $C n\sqrt{Q_{g_Q}}$ bound for $h$ independent of the twist. In standard Gaussian coordinates the component functionals of the rescaled variables have norm at most $C n$. Restrict their boundary span, of dimension at most $C m n^2$, to a ball of radius $c b^{-3/2}/n$. The orthogonal complement can be restricted to squared norm at most $C M$ with probability at least one half. This proves the cost and gives $\max_e |Y_e|\le r_b$ on the restricted domain. The Haar density correction is bounded by $C M r_b^2$ in absolute logarithm.

Expand the actual internal face action at the true background in the variables $Y$. Its constant term is that background action. Keep the entire linear functional. The quadratic term differs from the constant-field quadratic action by at most $C b M d_Q r_b^2$, since each local second derivative is Lipschitz in the finitely many background links and their distances from the constant comparison are at most $d_Q$. The cubic remainder costs at most $C b M r_b^3$. These estimates hold globally for the background angles by compactness. After these absolute errors the linear term cannot decrease the integral since the restricted Gaussian is symmetric and the average of the two opposite exponentials is at least one.

For the determinant (7) of the pressure calculation gives the loss $n^3 V_m(\theta_Q^0)+O(b^{-0.04}n^3/m^3)$. Replacing its main term by the sum of the true potentials in that cube has error at most $C n^3 d_Q/m^3$. The averaged errors are negligible in units $n^3/m^3$, since
$$
     m^4 \ell/n + b m^4 r_b^3
             +(1+b m^4 r_b^2)\,\operatorname{av}_Q d_Q=o(1)
$$
by (1) and (9).

Finally restore the removed site gauges, restricting them within $b^{-2}$ of identity at the cell boundaries. Join cells and both prescribed endpoints by links kept within $b^{-2}$ of their prescribed background values. All added faces consist of boundary or joining links or links at the fixed endpoints. They differ from their background actions by at most $C/b$ per face. This procedure costs at most $C m n^2\ell$ per cell including the gauge restrictions, auxiliary joining caps and the endpoint joins. The endpoint spatial half-weights are bounded below using the full nonnegative endpoint costs. The tree change of variables was only applied inside each cell, so none of these counts assumes gauge invariance at a fixed endpoint. Summing the estimates, $lN^2/m^3=O_\varepsilon(D)$, proving (8).

By (5), $\rho\le1$ and (7)–(8),
$$
                K^{l+1}(C_\psi,C_{\psi+\pi})
                              \ge e^{-(1+\varepsilon)D-o(D)} .        \tag{10}
$$
The same lower estimate holds with endpoints differing by at most $b^{-3}$ per link, since the ratio in the first and last step is bounded by $\exp(\pm C b^{-2}m N^2)$ by direct comparison. This is a subleading log cost.

## 6. From a path to an odd-sector lower bound

For any $U\in\mathcal G$, use [the slice extension](WILSON_COLUMN_EXTENSION.md) to reach $C_\psi$ and the reversed flipped path to reach $zU$ from $C_{\psi+\pi}$. All step counts can be chosen common to the original slices. Use (10) between these two paths. For the path pieces, restrict each integrated link to a cap of chord $b^{-3}$ around its prescribed value, including the join slices, all integrated time links and all endpoint changes of frame. The half-weights at the joins are accounted for by the corresponding raw steps. This costs at most $C(J_b+1)m N^2\ell$ in negative log measure plus an action cost $o(D)$ by (3) of the extension and the Lipschitz estimate on the caps. The volume cost is itself $o(D)$ because $J_b=O(b^{0.49})$ and $m\le b^{1/10000}$. One can use raw kernels on the path pieces as $\rho\le1$. With a common integer $k=O_\varepsilon(m\sqrt b)$ we obtain
$$
                 K^k(U,W)\ge e^{-(1+\varepsilon)D-o(D)}
                 \quad (U\in\mathcal G,\ 
                       \max_e |W_e-(zU)_e|\le b^{-3}).                \tag{11}
$$
Gauge changes made on a slice during the construction can be absorbed into its incident time links, or into the separate gauge invariances of the integrated kernel. The cap restriction in (11) is in the original frame.

One more multiplication removes the cap condition from the second argument. Its Haar volume is at least $\exp(-C m N^2\ell)$ and $K(W,V)\ge e^{-C b^{-2} m N^2} K(zU,V)$ there by direct comparison. Consequently
$$
        K^{k+1}(U,V)\ge c_D K(zU,V)\quad
            (U\in\mathcal G,\ \text{all } V),\qquad
                c_D=\exp(-(1+\varepsilon)D-o(D)).                    \tag{12}
$$
Only the first argument needs to be admissible.

Take a real normalized eigenfunction $f$ at the top eigenvalue $\lambda$ odd under $z$. This is a compact self-adjoint problem and the top is positive by the upper energy bound. If $\lambda<1/2$ the requested lower energy bound is automatic. Otherwise (4) applies. Since $|f(U)f(V)|-f(U)f(V)\ge0$ pointwise, the kernel inequality can be used without a sign problem,
$$
 \begin{aligned}
  1-\lambda^{k+1}
     &\ge \langle |f|,K^{k+1}|f|\rangle-\langle f,K^{k+1}f\rangle\\
     &\ge c_D \int_{\mathcal G}
           \big[ |f(U)|(K|f|)(zU)- f(U)(Kf)(zU)\big]\,dU\\
     &\ge 2 c_D \lambda\int_{\mathcal G} f(U)^2\,dU
       \ \ge c_D/2 .
 \end{aligned}
$$
Here $(Kf)(zU)=-\lambda f(U)$ and positivity gives $(K|f|)(zU)\ge\lambda |f(U)|$. Therefore $E_-\ge c_D/(2(k+1))$. Since $\log(k+1)=o(D)$, sending $\varepsilon$ to zero gives the missing inequality in (2).

This derivation uses the two spatial dimensions left after the short circle and the transfer direction have been chosen. The planar frame and the powers spent on the end extensions are special to that regime. Extrapolating (2) to $m$ comparable to a zero-temperature correlation length would require additional information at much larger lengths.
