# Periodic Wilson pressure up to almost square-root side lengths

21 December 2026 · Research draft · [Earlier pressure estimate](WILSON_PERIODIC_PRESSURE.md) · [Growing boxes](WILSON_GROWING_BOX_GAP.md) · [Application to the gap](WILSON_SHELL_GAP.md)

Work with the ordinary isotropic four-dimensional $SU(2)$ Wilson action and the normalization of [the periodic pressure calculation](WILSON_PERIODIC_PRESSURE.md#1-bound-and-normalization). Write $\ell=\log(2+b)$, $V=N^3$, $W=N^4$. For even $N$ and sufficiently large $b$, the estimate here is

$$
\boxed{\log\lambda\le\log\rho_N + O\big(V\ell^{130}/N^2\big),\qquad
 b^{1/6}\le N\le\sqrt b/\ell^{D_0},\quad D_0\ge 9.} \tag{P'}
$$

Here $D_0$ denotes the logarithmic power in the side restriction. We reserve $D$ for the four-dimensional link curl. The power 130 allows for the Fourier projections, the shell count and the small set of low modes. All constants and logarithmic losses are independent of $D_0$. In particular at a clock $k=O(\sqrt b)$ the upper error in $k\log\lambda$ is $O(\sqrt b\,N\ell^{130})$, which is $o(b)$ if $D_0>130$ or $N\le b^\alpha$ for fixed $\alpha<1/2$.

The analytic input is [the rectangle estimate (R1)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/rectangles.md) in the sibling project, used as in [§2 of the previous argument](WILSON_PERIODIC_PRESSURE.md#2-a-gauge-near-a-constant-background). We retain its periodic gauge interpolation, orbit integral and determinant normalization, checking their size below. The changes are a contraction that controls both the gauge and its gradient, and a Gaussian integral performed one frequency band at a time. This is a one-sided normalization bound. A spectral gap or a continuum limit needs additional estimates.

## 1. Periodic gauge and high gradients

The temporal kernel on each link is divided by $z_b=\int e^{-b(1-\operatorname{Tr}U/2)}dU$ with probability Haar. The periodic $N^4$ integral with this normalization is $\operatorname{Tr}T^N\ge\lambda^N$. All four sides are even and exceed $C\ell$. They lie below $3\lfloor\sqrt b/\ell^9\rfloor$. Full rectangles can be split into strictly shorter ones. By (R1) and the polynomial number of marked rectangles at least half the integral has the marks used in the earlier gauge construction. The path reordering error there is $O(N\ell/\sqrt b)=o(1)$ uniformly, and the transported slope accumulates $O(\ell/\sqrt b)$ per level at $O(\ell)$ levels.

Consequently, after removal of central seam signs in the trace, and rounding the constant background to the earlier mesh, it suffices to treat the gauge saturation of

$$
 U_e=\exp(A_i+z_e/\sqrt b),\qquad |A_i|\le C/N,\qquad
 \|z\|_\infty\le\ell^4 .
$$

The $A_i$ are constant in spacetime. For each face orientation the constant reference $F^{\mathrm{ref}}$ has $|c_p|=|\sqrt b\,\operatorname{Im}F^{\mathrm{ref}}_p|\le C\ell/N$ by the full winding commutator estimate. The background is rounded to mesh $b^{-2}$, so the background and sign choices cost $O(\ell)$ in the logarithm.

Use counting measure, the site gradient $d$, $\Delta=d^*d$ and $D^*D+dd^*=\Delta I$ on links. Put

$$
 u=\ell^{32}/N,\quad Q=1_{\{|p|_\infty>u\}},\qquad
 R=Q\Delta^{-1}d^*,\quad P=dR .
$$

Use principal Fourier coordinates and the complementary box for low modes. Its number of frequencies is $r\le C W u^4=O(\ell^{128})$. We have $u=o(1)$ and $Nu\to\infty$. As in [the earlier sup estimates](WILSON_PERIODIC_PRESSURE.md#3-integrating-high-frequency-gauge-directions),

$$
 u\|R\|_{\infty\to\infty}+\|P\|_{\infty\to\infty}\le C\ell^6 .
$$

Indeed a rectangular Fourier projection costs $O(\ell^4)$ by the four one-dimensional Dirichlet kernel bounds. Integrate the first and second heat-kernel differences up to $C u^{-2}\ell$. Their row norms are $O((1+t)^{-1/2})$ and $O((1+t)^{-1})$ respectively. This adds at most $O(u^{-1}\sqrt\ell)$ and $O(\ell)$ as factors. On the remaining high frequencies the heat gap $\gtrsim u^2$ absorbs polynomial dimension factors upon increasing the time constant.

**Controlling the nonlinear gauge.** On high site fields use

$$
 \|h\|_* =\max\{u\|h\|_\infty,\|dh\|_\infty\},\qquad
 \|h\|_*\le M=\ell^{12}.
$$

For a link $x\to y$ set $a=A_i+z_e/\sqrt b$, $s=h_x/\sqrt b$, $t=(h_x-h_y)/\sqrt b$ and choose $dh=h_x-h_y$. In a fixed smooth log chart write

$$
 \Phi(a,s,t)=\log(e^s e^a e^{-s+t}).
$$

All arguments are small since $M/(u\sqrt b)\le\ell^{-20}$. Crucially $\Phi(0,s,0)=0$ for every such $s$. Smoothness and $\partial_t\Phi(0,0,0)=I$ give

$$
 \|\partial_s\Phi\|\le C(|a|+|t|),\qquad
 \|\partial_t\Phi-I\|\le C(|a|+|s|+|t|).
$$

The transformed scaled field is $z+dh+E(h)$ with $E_e=\sqrt b(\Phi-a-t)$. The preceding bounds imply $E(0)=0$ and

$$
 \operatorname{Lip}_{*\to\infty}(E)\le
 C\frac{N^{-1}+(\ell^4+M)/\sqrt b}{u}\le C\ell^{-20}.
$$

In particular, the undifferentiated site value is never charged twice with a factor $u^{-1}$. The map $h\mapsto -R(z+E(h))$ has Lipschitz constant $O(\ell^{-14})$ in this ball and value at zero $O(\ell^{10})$. Its fixed point gives $Pz^g=0$ because $Pdh=dh$. The new field has sup norm at most $\ell^{13}$ for large $b$.

## 2. Cost of integrating the gauge orbit

For $H=2\pi^2 b^{3/2}$ the orbit lower bound needed here is

$$
 \int 1_{\{\|z^g\|_\infty\le\ell^{14}\}}
       e^{-\|Pz^g\|_2^2/2}\,dg
 \ \ge\ H^{-W}(2\pi)^{3(W-r)/2}(\det_Q\Delta)^{-3/2}
 \exp\{-C(W\ell^{28}/N^2+r\ell)\}. \tag{1}
$$

The integral uses the log chart just specified, with integrand zero outside the tube. Center at the representative from §1. As in [the previous orbit argument](WILSON_PERIODIC_PRESSURE.md#3-integrating-high-frequency-gauge-directions), integrate gauges $e^{\eta/\sqrt b}$ with each low orthonormal coefficient in $[-b^{-10},b^{-10}]$ and the high part Gaussian of precision $\Delta$. The diagonal variance is bounded by $W^{-1}\sum_{p\ne0}\Lambda_4(p)^{-1}=O(1)$ by four-dimensional shell counting, where $\Lambda_4$ is the symbol of $\Delta$. Restrict high sup norm to $\ell$, losing at most a factor two. These gauges stay in the enlarged tube. The Haar density correction costs $O(W\ell^2/b)$.

In the scaled link log, terms through second degree beyond $z+d\eta$ are color cross products containing a gauge argument, of size $O(\ell^{14}/N)$. The rest is $O(\ell^{27}/N^2)$ because each term again contains a gauge argument. The expected pairing of $dQ\eta$ with the projected second-degree terms vanishes for the high gauge field alone. A fixed link vector acts by a skew color matrix against a color-scalar covariance, and cubic moments vanish. Both properties persist after the symmetric cutoff. The low coefficients contribute negligibly by the polynomial dimension and the $b^{-10}$ bound. Squaring and using $\|P\|_{2\to2}=1$ leaves an expected extra cost $O(W\ell^{28}/N^2)$. Jensen's inequality and the low-coordinate volume give (1). No count of gauge representatives enters.

## 3. Keeping the ordinary curl

Insert the orbit integral divided by (1) on the corresponding saturation, move the gauge onto the link variables by invariance, and enlarge to the full tube. In that tube the scaled face expansion of [the earlier calculation](WILSON_PERIODIC_PRESSURE.md#4-a-periodic-gaussian-upper-bound) reads

$$
 \sqrt b\,\operatorname{Im}U_p
 =c_p+(Dz)_p+(Bz)_p+b^{-1/2}C_p(z,z)+O(\ell^{42}/N^2).
$$

Here $B$ has finite range, with skew color blocks of norm $O(1/N)$, and $C$ sums cross products of signed neighboring link inputs. This follows by multiplying the quaternion exponentials through degree two, keeping the purely constant term exact. Every higher term with a fluctuation is bounded using $b^{-1/2}\le N^{-1}$ and $\|z\|_\infty\le\ell^{14}$.

By periodicity $\langle Dz,c\rangle=0$. Use $1-\operatorname{Tr}U/2\ge|\operatorname{Im}U|^2/2$, expand around $Dz$ and drop the nonnegative squared remainder. With the gauge factor included, the action is bounded below by

$$
 \frac12\langle Qz,M_0 Qz\rangle+F(z)-O(W\ell^{56}/N^2),\qquad
 M_0=D^*D+P,\qquad
 F(z)=\langle Dz,Bz\rangle+b^{-1/2}\langle Dz,C(z,z)\rangle .
 \tag{2}
$$

Only the low part of the free quadratic form was discarded. In particular the covariance on high fields is independent of the background and scalar in color. The quadratic interaction with $B$ is estimated together with the cubic term.

## 4. Integrating a frequency shell at a time

Fix the low part $l=(I-Q)z$. Its sup norm is $O(\ell^{18})$ by the rectangular projection bound. On high fields write the independent centered Gaussian shells as

$$
 Y_j=M_0^{-1/2} G_j,\qquad
 2^{j-1}u<|p|_\infty\le s_j=\min(2^j u,\pi),
 \qquad j=1,\ldots,J .
$$

Here $G_j$ is standard normal on the real subspace of that shell, $J$ is the first index reaching $\pi$, and $S_j$ denotes its orthogonal projection. The boxes are invariant under complex conjugation of real Fourier data, including the Nyquist frequencies. There are $O(\ell)$ shells. In the gradient direction $M_0=I$ and on the transverse subspace it equals $\Lambda_4(p) I$, so

$$
 \|M_0^{-1/2}S_j\|_{2\to2}\le C/s_j.
$$

For any field $v$ supported in the box $|p|_\infty\le s_j$, Parseval gives $\|Dv\|_2\le C s_j\|v\|_2$. This is the only frequency-dependent derivative bound needed.

**An extension that preserves the cancellations.** Clip each real component of $Y_j$ to $[-\ell^{20},\ell^{20}]$ and project it back onto the same shell,

$$
 Z_j=S_j\operatorname{clip}_{\ell^{20}}(Y_j),\qquad
 z_j=l+\sum_{i\le j}Z_i,\quad z_0=l .
$$

On the original tube each $Y_j=S_j z$ has sup norm $O(\ell^{18})$, so the replacement is exact there. Everywhere the difference of two rectangular projections bounds $\|Z_j\|_\infty$ by $C\ell^{24}$. Thus $\|z_j\|_\infty\le\ell^{26}$ for large $b$. The clip is nonexpanding in Euclidean norm and the final projection is orthogonal. The map $G_j\mapsto Z_j$ is $C/s_j$-Lipschitz in that norm. It has a law invariant under changing the sign of any one color throughout the field, since all linear operations act identically on the colors and clipping is odd. Independence between shells is preserved.

For fixed lower shells put $v=z_{j-1}$ and $F_j=F(v+Z_j)-F(v)$. Its conditional mean is **exactly zero**. Terms containing one random factor have zero mean, as do those with three. With two random factors, the quadratic term contracts distinct colors because every block of $B$ is skew. In the cubic term the scalar triple product has three distinct color indices. A sign flip of one random color kills each of these expectations. No independence across links within a shell is assumed.

**Uniform conditional exponential moment.** Between two realizations of the current shell let $w$ be their field difference. Along the segment between the two partial fields $v+Z_j$, write the running field as $a$. It has Fourier support in the box of radius $s_j$ and sup norm at most $\ell^{26}$. The derivative of $F$ in direction $w$ is

$$
 \langle Dw,Ba+b^{-1/2}C(a,a)\rangle+
 \langle Da,Bw+b^{-1/2}[C(w,a)+C(a,w)]\rangle .
$$

Bound $\|Da\|_2$ by $Cs_j\sqrt W\ell^{26}$ and $\|Dw\|_2$ by $Cs_j\|w\|_2$. The local products satisfy $\|C(a,w)\|_2+\|C(w,a)\|_2\le C\|a\|_\infty\|w\|_2$, by bounded incidence. Consequently the derivative is bounded in absolute value by

$$
 C \sqrt W\,\ell^{52} s_j\|w\|_2/N .
$$

The factor $s_j$ cancels the covariance cost $1/s_j$. This cancellation uses the absence of higher frequencies in $a$, even when the derivative falls on the fixed lower field. As a function of $G_j$, the increment has Lipschitz constant at most $C\sqrt W\ell^{52}/N$ uniformly over the lower shells. The elementary Gaussian rotation estimate from [the earlier cubic bound](WILSON_PERIODIC_PRESSURE.md#the-cubic-interaction) now gives

$$
 \mathbb E_{G_j} e^{-F_j}\le\exp(CW\ell^{104}/N^2).
$$

In detail, for an independent copy $G_j'$ Jensen bounds the centered moment by $\mathbb E\exp(F_j(G_j')-F_j(G_j))$. Write the difference along a rotation of the two standard normals through $\pi/2$. At each angle the velocity is standard normal independent of the current point. Jensen in the angle, followed by the scalar Gaussian moment formula, gives log cost at most $\pi^2/8$ times the squared Lipschitz constant. Smoothing gives the same estimate for the clipped function.

The low term satisfies $|F(l)|\le C W u\ell^{78}/N=C W\ell^{110}/N^2$ by the same Fourier bound at radius $u$. The high Gaussian integral with its original indicator is bounded by the unrestricted expectation of $e^{-F(z_J)}$ because the extension agrees on the tube and the integrand is positive. Telescope $F(z_J)=F(l)+\sum_j F_j$ and integrate **highest frequency first**. After conditioning, the top remaining increment is the only term depending on its own shell. Its bound is uniform over every value of the lower shells. This proves

$$
 \mathbb E\left[1_{\{\|l+\sum Y_j\|_\infty\le\ell^{14}\}}
              e^{-F(l+\sum Y_j)}\right]
 \le\exp(CW\ell^{110}/N^2).
 \tag{3}
$$

In particular no absolute bound proportional to the whole volume times $b^{-1/2}$ is incurred, and no small-probability estimate under the interacting law is needed.

## 5. Determinants and time normalization

There are $12r$ real low link coordinates, each bounded by $C\sqrt W\ell^{14}$ on the projected tube in an orthonormal basis. This costs $O(r\ell)$ in log volume. Equations (2)–(3) leave the free high integral

$$
 (2\pi)^{6(W-r)}(\det_Q\Delta)^{-9/2}
$$

up to the stated errors. Combine its determinant with the inverse orbit bound (1). The link Haar factors $H^{-4W}$, the orbit factor $H^W$ and the electric normalization $z_b^{-3W}$ cancel all powers of $H$ since $z_b=H^{-1}(2\pi)^{3/2}(1+O(b^{-1}))$. The residual powers of $2\pi$ cost $O(r)$ in the logarithm. Restoring nonzero low frequencies in the determinant costs $O(r\ell)$. Altogether

$$
 \log\operatorname{Tr}T^N\le -3\log\det{}'\Delta+
 O(W\ell^{110}/N^2+r\ell+W/b).
$$

For spatial frequencies $p=2\pi j/N$, set $\Lambda(p)=4\sum_{i=1}^3\sin^2(p_i/2)$ and $\omega(p)=2\operatorname{arsinh}(\sqrt{\Lambda(p)}/2)$. The temporal Fourier product of the nonzero-spatial-mode symbol is $e^{N\omega(p)}(1-e^{-N\omega(p)})^2$. The spatial zero mode contributes $N^2$ after the constant is removed. As $N\omega(p)\ge c|j|$ for principal representatives, the nonzero correction logs sum to $O(1)$. Thus

$$
 -3\log\det{}'\Delta=N\log\rho_N+O(\log N),
 \qquad \rho_N=\exp(-3\sum_p\omega(p)).
$$

Since $r\ell=O(\ell^{129})$ and $W/b\le W/N^2$, taking the $N$th root proves (P'). The use of a polynomially growing lower endpoint ensures that $u=o(1)$ and the number of shells is logarithmic. The argument requires the rectangle input throughout the specified window and does not give a comparison at exponentially large spatial periods.
