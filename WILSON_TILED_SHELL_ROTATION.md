# Applying the local force estimate on overlapping Wilson cubes

30 December 2026 (New York) · Proposed analytic proof for review · [Local estimate](WILSON_LOCAL_CHART_FORCE.md) · [Result and scope](WILSON_TILED_MIXED_COST.md)

## 1. The identity to prove

Use the [selected shell construction](WILSON_SELECTED_SHELL_CHARGE.md#2-smoothing-with-the-outer-weights) and the [resolvent with $\tau=9/10$](WILSON_SELECTED_SHELL_SYMMETRY.md#2-the-retained-square). Put $b=B^2$, $g=B^{-1}$ and take
$$
  1/2\le a<v<d\le .821,\quad M_0=2b^a,\quad M=2^{\lfloor v\log_2 b\rfloor},
  \quad s\asymp B^{.655},\quad \nu\asymp B^{.750},
$$
with $s,\nu$ dyadic. Use the same $\omega,k$ and free links $F_i$ as before. Each $i$ marks a link with tail at the origin in its own coordinates. We assume the bounds used in [the radial pairing](WILSON_SELECTED_SHELL_SYMMETRY.md#4-the-radial-pairing),
$$
 \begin{gathered}
   \sum_i\|f_i\|_2^2\le1,\qquad
   \sum_i\|f_i-c_i\|_2^2=o(1),\qquad
   G=\sum_i\mathbb E\sum_{l\in F_i}(\omega_{il}/k_l)|D_l f_i|^2=O_m(\log b),
   \qquad \sum_i\mathbb E\sum_{l\in F_i}|gD_l f_i|^2=O(1).
 \end{gathered}                                                       \tag{1}
$$
Here $c_i$ are the normalized first conditional colors. The last assertion follows directly by spectral calculus since $x(\tau b/(x+\tau b))^2\le\tau b/4$ and $6\le k_l\le20$. The $f_i$ have the interior gauge identities. The [large-box assumptions and selection inputs](WILSON_SELECTED_SHELL_CHARGE.md#1-result-and-inputs) apply. Their use is detailed below.

Use the [extended contractions $A_n$](WILSON_SHELL_FRAME_EXTENSION.md), dyadic spatial hats $\theta_n$, and logarithmic radial function $\phi$ from [the earlier rotation](WILSON_SELECTED_SHELL_CHARGE.md#4-a-rotation-using-different-frames-at-different-distances). At tail distances $M_0\le r=|y-x|\le M$, for $i=(x,\mu),j=(y,\lambda)$ define
$$
     K_{ij}=\frac{(y-x)_\lambda}{r^2 \log(M/M_0)}
        \mathcal R(f_i)\sum_n\theta_n(y-x)A_n^x(y),\qquad
              \mathcal R(f)e=[e,f].
$$
Use zero elsewhere. We prove
$$
              \boxed{8+o_m(1)=\sum_{ij}\mathbb E
                          \langle D_j f_i,K_{ij}\rangle_{\rm HS}.}     \tag{2}
$$
The rest of the exchange proof uses (2) and the shell averages of the incident face chords. This note replaces the estimate that previously restricted (2) to $d\le .661$.

## 2. Two different cutoffs

Use the original [large-cube and inner-path cutoff $\chi_i$](WILSON_SELECTED_SHELL_CHARGE.md#3-localizing-the-field-and-the-anchor). For a fixed root suppress $i$ and work in relative coordinates. For the dyadic lengths $(\log B)^2\le n\le M$, write $P_n$ for the cube of maximum radius $32n$. Use the bounds
$$
 \begin{gathered}
 t_0=B^{-1+1/128},\quad \eta=B^{-.995},\quad t=B^{-.990},\quad \delta=B^{-.660},\\
 \sum_i\mathbb E\chi_i |f_i|^2=1-o(1),\qquad |D\sqrt{\chi_i}|\le C_m B .
 \end{gathered}
$$
On $\chi_i>0$ there exist comparison fields $W^n$ on $P_n$ with raw counting chord error at most $n\eta$ and log and primitive bounds $t_0$ in Coulomb frames $C_n$. This uses the [selected chart estimate](WILSON_SELECTED_CHART_DISTANCE.md#1-statement) at radii $32n$, which still fit below $S^{7/5}$ for this fixed polynomial range. Align $C_n$ as in [the successive frame estimate](WILSON_SHELL_FRAME_EXTENSION.md#1-what-will-be-differentiated), giving
$$
   \|A_n-C_n\|_{\ell^2(D_n)}+\|C_n-C_{n/2}\|_{\ell^2(D_n)}\le C n^2 t ,
              \quad D_n=\{|x|_\infty\le4n\}.
$$
The second term starts at the second length. These frames can depend on the root. No derivative will be taken on them.

For every integer center $z$ introduce the tile $T_z$ of maximum radius $16s$ and let $d_z$ be product chord distance on its internal links to the compact set admitting a Coulomb frame with log and canonical primitive sup norms summing to at most $t$. Set $\beta_z=\kappa(d_z/\delta)^2$ where $\kappa$ is one through $1/2$, zero from one, linear between. Thus $|D\sqrt{\beta_z}|\le C/\delta$. We now use the **actual rooted section** on $\beta_z>0$.

To justify (1) of the [local estimate](WILSON_LOCAL_CHART_FORCE.md#1-local-statement), begin in the frame of any chart within distance $\delta$ of the sampled links. The link logs are $v+e_0$ with $\|e_0\|_2\le C\delta$ by smoothness on a fixed ball. The [counting second norm correction](WILSON_SELECTED_CHART_DISTANCE.md#4-an-actual-chart-on-a-smaller-range) applies with error $C\delta$. Its mean-zero exponent satisfies
$$
     \|D_0\zeta\|_2+\|\zeta\|_\infty\le C\delta,\qquad
                        \|\zeta\|_2\le C s\delta .
$$
The last bound follows by the open Poincaré inequality on a cube, or by summing differences on each coordinate line. Before rooting, the resulting log differs from $v$ in counting second norm by at most $C(\delta+t s\delta)\le C'\delta$. Indeed the conjugation of $v$ costs $Ct\|\zeta\|_2$ and the other terms cost $C(\|D_0\zeta\|_2+\|e_0\|_2)$. Apply the constant rerooting also to $v$ in this decomposition. The primitive of the error has sup norm at most $C\delta$ by the bounded second norm of each row of $T^*$. The same reasoning holds through distance $2\delta$, providing the required margin. [Uniqueness](WILSON_PRIMITIVE_GAUGE.md#2-uniqueness-without-diameter-times-the-link-norm) and [local smoothness](WILSON_LARGE_FRAME_DERIVATIVE.md#2-inverse-kernels) identify the rooted chart there. Denote its adjoint frames by $O_z(y)$ and its logs by $u^z$.

## 3. Counting the tiles and comparing their frames

Write $w_n(y)=\phi(y)\theta_n(y)$. For $n\ge\nu$, only use centers with $w_n(z)\ne0$. They have radius comparable to $n$ and their tiles are contained in $P_n$ and inside the free patch for all sufficiently large $B$, since $s=o(\nu)$. At these centers put
$$
                      p_z=\|U-W^n\|_{\ell^2(T_z)} .
$$
Call a center reliable for this comparison when $p_z\le\delta/2$. The [restriction argument](WILSON_SMOOTH_CURL_COMPARISON.md#3-obtaining-all-smaller-charts-from-a-large-chart) puts $W^n$ on the tile in a chart of size $C t_0\log^2(2s)\le t$. Therefore $\beta_z=1$ at a reliable center. At fixed $n$ each link occurs in $O(s^4)$ tiles. Even counting all integer centers,
$$
          \sum_z p_z^2\le C s^4 n^2\eta^2,\qquad
          \#\{z:p_z>\delta/2\}\le C s^4 n^2\eta^2/\delta^2.          \tag{3}
$$
These are deterministic inequalities on the support of $\chi_i$. The reliability test is only for bounding errors.

For unit color $e$ in the root frame put $e_z=A_n(z)^\top e$. For outputs $|y-z|_\infty\le 2s$ and each link direction, define
$$
    B_{z,y}=O_z(y)^\top [e_z,u^z_y],\qquad
    B^n_y=C_n(y)^\top[e,u^n_y],
$$
where $u^n$ are the large comparison logs. Take $\beta_z B_{z,y}=0$ when $\beta_z=0$. Write $[\cdot]_{2,z}$ for the spatial second norm on these outputs divided by $s^2$. At reliable centers we have
$$
     [B_z-B^n]_{2,z}\lesssim_{\log}
           t/s+\delta/s^2+t\delta+t|A_n(z)-C_n(z)|.                  \tag{4}
$$
Here are details of the two frame changes. First restrict $W^n$ and root its tile frame at $z$. On the interior its transition from the large frame, based at $z$, has edge differences bounded by $C_{\log} t/s$ by [the overlap estimate](WILSON_OVERLAP_ROTATION.md#1-the-estimate). Equivalently use the restriction proof's weighted derivative bound at distance comparable to $s$ from the wall. Its change from its value at $z$ is at most $C_{\log} t$. Consequently its tile frame at $y$ differs from $C_n(z)^\top C_n(y)$ by $O_{\log}(t)$, and its log differs from $C_n(z)^\top u^n_y$ by $O_{\log}(t/s+t^2)$. The log comparison follows by conjugating at the tail and using the Lipschitz logarithm on the residual head rotation.

Next restore the sampled links on this tile starting from that restricted frame as in §2. The adjoint prefactors change by $O(\delta)$ pointwise, and rooting both frames at $z$ changes the previous log error in spatial root mean square by $O(\delta/s^2+t\delta)$. The $t\delta$ allows for the final common rotation of the correction. The color bracket commutes with rotations. These estimates, and replacement of $C_n(z)$ by $A_n(z)$ only on the root color, give (4). At every other center,
$$
                   [\beta_z B_z-B^n]_{2,z}\le C(t+\delta/s^2)\le C't
$$
by the decomposition on every active tile. This bound is used after the local force has been integrated.

## 4. The averaged skew tensor

Set $N_s=\sum_z q_z(y)\asymp s^4$, independent of $y$ by translation. Use the [local symmetric kernel $L_z$](WILSON_LOCAL_CHART_FORCE.md#1-local-statement). For links $l,k$ of the same positive direction, at tails $y,x$, put
$$
  \mathcal M^e_{lk}=
      \frac1{N_s}\sum_{n\ge\nu}\sum_z w_n(z)\beta_z L_z(y,x)
               O_z(y)^\top \operatorname{ad}_{e_z} O_z(x).           \tag{5}
$$
Take zero on other direction pairs. The length list ends at $M$. This is skew under block transposition, including the same-link blocks. It is Lipschitz at each finite volume by the chart margin, the global Lipschitz extensions $A_n$, and the factor $\beta_z$. Both slots in each term lie in $T_z$ and at radius comparable to $n$. The same center and color are used for both slots.

As in [the earlier velocity computation (7)](WILSON_SELECTED_SHELL_CHARGE.md#4-a-rotation-using-different-frames-at-different-distances), take the actual gauge velocity $V^e$ of the interpolated large frames with the fixed inner path correction. Denote the scalar velocity there by $L^e$ to distinguish it from the local kernels. In the dual norm $\|X\|_*^2=\sum_l k_l |X_l|^2/\omega_{il}$ we have
$$
              V^e-L^e=\sum_{n\ge\nu} w_n B^n
                                  +o_m((\log b)^{-1/2}).             \tag{6}
$$
That computation is unchanged. The small-shell cost is at most logarithms times $\nu t$, the quadratic velocity remainder costs logarithms times $M t^2$, and both vanish by a power. In particular the scalar term keeps the head transport $\operatorname{Ad}_{U_l} C_n(y+\hat\lambda)^\top$ for direction $\lambda$. On all the shells of (5), passing from counting norm to the dual norm costs at most $C_m\sqrt{\log b}/n$.

We replace the right side of (6) by $\mathcal M^e\mathcal J(U)$ in the pairing with $\chi_i\langle[e,f_i],df_i\rangle$. First apply the local result (2) to every relative center $z$ and root $i$, with
$$
                   H_{iz}=\sqrt{\chi_i}\sqrt{\beta_z}\, f_i .
$$
At fixed relative $z$, $\sum_i\mathscr N(H_{iz})^2\le C_m$ by (1) and the cutoff bounds $|gD\sqrt\chi|\le C_m$ and $|gD\sqrt{\beta_z}|\le Cg/\delta$. The local force involved is exactly $O_z(x)\mathcal J_k(U)$. Replacing its convolution by $q_z(y)u^z_y$ inside (5) costs at most
$$
          C_{\log,m}\,n\mathcal E
$$
per length for the square root of the sum over $i$ of the expected squared dual errors weighted by $\chi_i |f_i|^2$. To see this, for each $y$ at most $C s^4$ centers contribute, so Cauchy–Schwarz costs $C/s^4$ times the sum of the squared errors. Use $\beta_z^2\le\beta_z$ and $|e_z|\le1$. The local bound summed over $y,i$ gives $C_{\log,m}s^4\mathcal E^2$ at each $z$. There are $O(n^4)$ centers and the squared dual weight costs $C_m(\log b)/n^2$. This proves the stated estimate without any independence between tiles or roots.

It remains to compare $N_s^{-1}\sum_z w_n(z)\beta_z q_z(y)B_{z,y}$ with $w_n(y)B_y^n$. Apply the same averaging inequality to (4). The term involving $A_n(z)-C_n(z)$ costs $C_{\log,m} n t^2$ by its counting norm bound. For centers outside (4) the cost is at most logarithms times $t\sqrt{\#\mathrm{unreliable}}/n$ by (3). Replacing $w_n(z)$ by $w_n(y)$ on $B_y^n$ costs at most logarithms times $s t$, since the slope is $O(1/n)$ and $|z-y|\le s$. We are left with the normalized sum of $q_z(y)$, which is one. The total error at this length, including the force term, is bounded by
$$
       C_{\log,m}\big(n\mathcal E+s t+s^2 t\eta/\delta\big).          \tag{7}
$$
The deterministic comparisons hold for each choice of the comparison fields. They bound the difference between the actual force expression and a radial pairing with the measurable extensions, as detailed below. The comparison fields need no law or measurable selection.

## 5. Derivative of the tensor

Write $\Omega=\operatorname{diag}(\omega_{il}/k_l)$ on the free patch. The absolute block row and column sums at each length are bounded by $C s^2$ by the kernel sum and the $O(s^4)$ centers per slot. Geometric summation over lengths, using the support at radii comparable with $n$, gives
$$
 \|\Omega^{-1/2}\mathcal M^e\|_{\rm op}\lesssim_{\log,m}s^2/\nu,
 \qquad
 \|\Omega^{-1/2}\mathcal M^e\Omega^{-1/2}\|_{\rm op}
                                  \lesssim_{\log,m}s^2/\nu^2 .
$$
We need the actual contracted derivative in the [skew identity](WILSON_SELECTED_SHELL_CHARGE.md#6-integration-and-constants). Use **unit-speed** derivatives $D_j$ now and component indices. Put
$$
 Z(N)=\sum_l\left((N\mathcal J)_l-g^2\sum_j D_j N_{lj}\right)D_l
                     -\frac{g^2}2\sum_{lj}N_{lj}[D_j,D_l] .
$$
We bound $Z(\mathcal M^e)-\mathcal M^e\mathcal J$ in the dual norm on $\chi_i>0$. Fix a length and a center, before dividing by $N_s$.

* When the derivative hits $O_z(y)$ or $e_z$, the full raw derivative row has norm at most $C_{\log}$ by [the local derivative bound (3)](WILSON_LOCAL_CHART_FORCE.md#2-differential-and-summation-bounds) and the global anchor bound. Apply Cauchy–Schwarz against the second norm of the $L_z$ row. This costs $C_{\log}$ per output. The Lie bracket involves only the same link and also costs at most a constant.
* When it hits $O_z(x)$ on its own input slot, sum over its three colors first. The last bound of that same (3) gives a list of spatial root mean square at most $C(t+\delta/s^2+1/s^2)$. Convolution with $|L_z|$ costs $C s^2$ in counting second norm. The resulting root mean square cost on this tile is at most $C(1+s^2 t)$. The contracted derivative is essential here.
* When it hits $\beta_z$, the derivative row has norm at most $C/\delta$. The kernel row has second norm $C_{\log}$. This term vanishes almost everywhere on the reliable centers, including at plateau levels by the weak derivative chain rule.

Multiply by $g^2$, restore the center average and use (3) on the last term just as for (7). The resulting dual cost per length is
$$
        C_{\log,m}\big(n g^2(1+s^2 t)+g^2 s^2\eta/\delta^2\big).      \tag{8}
$$
This reasoning also covers links on the edge of the spatial support because the kernels are smooth cutoffs with the stated difference bounds. The extra term in $Z(\chi_i\mathcal M^e)$ is $-g^2\mathcal M^e D\chi_i$. Its dual norm is at most $C_{\log,m}\sqrt{\chi_i}\,g s^2/\nu$ by §2 and the first operator bound.

## 6. Integration and powers

For the one-form $\alpha^e=\langle[e,f_i],df_i\rangle$ use
$$
     \mathbb E\,\alpha^e(Z(N))
             =\frac{g^2}2\mathbb E\sum_{lj}N_{lj}\,
                            d\alpha^e(D_j,D_l),\qquad
     d\alpha^e(D_j,D_l)=2\langle[e,D_j f_i],D_l f_i\rangle .
$$
This follows by the raw Haar product rule and skew symmetry, including equal-link commutators. It extends by first Sobolev approximation in the finite free patch as in the earlier proof. Take $N=\chi_i\mathcal M^e$. By the second operator bound, the integrated right hand sides summed over roots and basis colors are bounded in absolute value by $C_{\log,m}g^2 s^2 G/\nu^2$. Each dual error estimated above pairs against the weighted derivative with total cost at most the stated bound times $C\sqrt G$, using Cauchy–Schwarz over fields and roots. In the cutoff derivative term use $\sum_i\mathbb E|f_i|^2\le1$.

For clarity the exponents of $B$ before fixed powers of logarithms are bounded as follows, using $n\le B^{1.642}$.

| Contribution | Upper exponent |
|---|---:|
| $nt/s,\ n\delta/s^2$ | $-.003,\ -.328$ |
| $nt\delta,\ n\delta^3,\ ns^2 t^3$ | $-.008,\ -.338,\ -.018$ |
| $s t,\ s^2t\eta/\delta$ | $-.335,\ -.015$ |
| $ng^2,\ ng^2s^2t,\ g^2s^2\eta/\delta^2$ | $-.358,\ -.038,\ -.365$ |
| $gs^2/\nu,\ g^2s^2/\nu^2$ | $-.440,\ -2.190$ |

Consequently (7)–(8) and the remaining integrated errors tend to zero after summing all $O(\log b)$ lengths. In comparison, the old absolute quadratic bound $n s^2 t^2$ would have upper exponent $+.972$ here.

By covariance $Df_i[V^e]=[e,f_i]$ and $\sum_e|[e,f_i]|^2=8|f_i|^2$. The left side of the gauge pairing with $\chi_i$ thus sums to $8+o(1)$. Equations (6)–(8) and the skew identity remove everything except the scalar velocity. To make the conclusion independent of comparison choices, perform the [radial replacements](WILSON_SELECTED_SHELL_SYMMETRY.md#4-the-radial-pairing) pointwise before integrating. Transport the head frame to the tail, use the shell second norm bound to replace it by $A_n$, and replace the radial difference by the first derivative outside the two unit boundary layers. The squared dual error is $o_m(1/\log b)$ by that calculation, since the chord and frame hypotheses and the annulus length are unchanged. The same scalar cost estimate permits removing $\chi_i$ from the final pairing by its retained mass. All integrated terms now use only actual fields, the cutoffs and the fixed extensions. This proves (2).

[Consequence for the response](WILSON_TILED_MIXED_COST.md) · [Exponent record](data/wilson_tiled_force_checks.json) · [Lean checks](UnifiedTheory/Audit/WilsonTiledForceBounds.lean)
