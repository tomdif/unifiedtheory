# An extension from a slice with arbitrary center signs

25 December 2026 AST · Proof for review · [Planar gauge](WILSON_PLANAR_GAUGE.md) · [Application to the spectrum](WILSON_COLUMN_SPECTRUM.md) · [Column pressure](WILSON_COLUMN_PRESSURE.md)

## 1. Data and cost

Use the spatial torus $m\times N\times N$ with
$$
           2\le m\le b^{1/10000},\qquad N\ge m\sqrt b,\qquad
           \ell=\log(2+b),\qquad \delta=b^{-3/100}.
$$
Only elementary powers are needed in this note. Write $\langle\cdot\rangle$ for the **sum divided by $N^2$**, including any sum over the short direction, and use $x$ for a site on the transverse $N\times N$ torus. On a spatial field $U$ let $\theta_x\in[0,\pi]$ be the angle of the straight winding around the short circle and put $X_p=b(1-\Re U_p)$ per spatial face. Call $U$ admissible if
$$
        \langle\sin^2\theta\rangle\le\delta,\qquad
            \left\langle X_p\mathbf1_{X_p>\ell^2}\right\rangle\le\delta.    \tag{1}
$$
These are spatial averages. No pointwise bound is imposed. In particular the nearest center can differ from column to column.

Let $z$ multiply the closing links in the compact direction by $-1$. There exists a path of $J_b=O(b^{0.49})$ ordinary time steps from $U$ to a spatial field $C_\psi$, up to gauge at either end, where
$$
    C_\psi:\quad \text{all transverse links identity},\qquad
      \text{each compact link at }x\text{ equal to } e^{\psi_x a/m}
$$
for a fixed unit imaginary quaternion $a$. The number of steps can be chosen independently of $U$. The real field $0\le\psi_x\le\pi$ satisfies
$$
   \begin{split}
   &\#\{x:\psi_x\notin\{0,\pi\}\}/N^2\le C\delta,\qquad
   \langle|\nabla\psi|^2\rangle\le C m^2\ell^2\delta/b .              \tag{2}
   \end{split}
$$
All spatial faces of all slices, including endpoints, and all time faces of the path have total Wilson cost
$$
                \sum_p X_p=o\left(\frac{\sqrt b}{m^2}N^2\right).      \tag{3}
$$
The flipped path extends $zU$ to $C_{\psi+\pi}$ with the same order of cost. More precisely it ends at $zC_\psi$, which can be joined to $C_{\psi+\pi}$ by one time step of zero electric cost using a gauge depending only on the short coordinate. This gauge commutes with the common axis. We allow that step on both paths.

The issue with replacing every winding immediately by its nearest sign is that a jump between adjacent columns could then carry order $b$ cost per step. Instead we narrow the region of intermediate angles, use a short change of axis, and widen the region again. All phases are real representatives in these estimates.

## 2. Preparation and a planar frame

Use axial gauge in the compact direction, keeping only the closing links $W_x$. Write $A_i(e)$ for a transverse edge at compact layer $i$, $0\le i<m$, and $A=A_0$. For each transverse edge $e=(x,y)$ define
$$
        d_e=\max_i |A_i(e)-A(e)|+|W_x-A(e)W_y A(e)^{-1}| .
$$
Using the compact plaquettes of $e$ in sequence, including the wrap, gives $d_e^2\le C m b^{-1}\sum_{p\text{ along }e} X_p$. In particular
$$
                         \langle d^2\rangle\le C m^2\ell^2/b .         \tag{4}
$$
Let $I$ denote the sites with $\pi/12\le\theta_x\le11\pi/12$. Mark an edge if it has an endpoint in $I$ or its endpoints are in opposite components of $[0,\pi]\setminus I_{\rm ang}$, where $I_{\rm ang}=[\pi/12,11\pi/12]$. Denote the edge set by $E_*$. By (1) only a fraction $C\delta$ of the sites are in $I$. A jump directly between the two remaining components requires $d_e\ge c>0$, hence the fraction of such edges is bounded by $C m^2\ell^2/b$ by (4). Consequently
$$
          \langle \mathbf1_{E_*}\rangle\le C\delta,\qquad
          \langle \mathbf1_{E_*}d^2\rangle
                              \le C m^2\ell^2\delta/b .                \tag{5}
$$
For the second inequality sum the contribution below $\ell^2$ on marked edges and charge the remainder by the second bound of (1).

Use the [planar gauge estimate](WILSON_PLANAR_GAUGE.md) on $A$, extending that site rotation to every compact layer. It conjugates the $W_x$ and preserves (4)–(5). Put $L_e=|\log A(e)|$ with any minimal logarithm. The plaquette square average on this plane is at most $C\ell^2/b$ by (1). Equation (2) of the planar proof and $L_e\le C|1-A(e)|$ give
$$
 \begin{split}
       \langle L^2\rangle&\le C b^{-1/2}\ell,\qquad
       \langle L^{7/2}\rangle\le C b^{-7/8}\ell^{7/4},\\
       \langle\mathbf1_{E_*} L^2\rangle
                       &\le C b^{-1/2}\ell\,\delta^{3/7}.               \tag{6}
 \end{split}
$$
The last bound uses Hölder. First replace all $A_i$ by $A$ in one step, keeping the compact links. With time links identity the electric cost per area is at most $C b m\langle d^2\rangle$ and all spatial costs at either endpoint are at most $C m^2\ell^2$ per area from (1) and (4).

## 3. Equivariant deformation toward the two signs

Write $W_x=e^{\theta_x v_x}$ for a unit imaginary $v_x$ chosen arbitrarily at a center. Pick $s$ uniformly in $[\pi/3,2\pi/3]$. Let $w_0=\pi/12$, $w_*=b^{-1/4}$, and for $w_*\le w\le w_0$ put
$$
   f_{s,w}(\theta)=\pi\max(0,\min(1,(\theta-s+w)/(2w))),\qquad
         P_x(w)=e^{f_{s,w}(\theta_x)v_x},\qquad
         Q_x(w)=e^{f_{s,w}(\theta_x)a} .
$$
The $P$ field is equivariant under conjugation. Both are identical signs outside the active band $|\theta_x-s|<w$, which lies in $I$.

Set $d_0=\lceil b^{0.49}\rceil$. Spend $d_0$ steps moving the original angle linearly to $f_{s,w_0}(\theta_x)$ along $v_x$ with all transverse links $A$. The angular displacement is at most $C\sin\theta_x$. The intermediate maps on the group are uniformly Lipschitz and conjugation equivariant. Indeed the angular derivatives are bounded, and the sine of the new angle is bounded by $C\sin\theta$ by the endpoint conditions. Thus the wrap plaquette chords remain bounded by $C d_e$. In units per area the temporal and spatial costs are at most
$$
               C(b\delta/d_0+d_0 m^2\ell^2).                          \tag{7}
$$
A compact temporal plaquette here means a face using the added time direction and a compact link. In this gauge only the closing compact link changes.

Now decrease $w$ from $w_0$ to $w_*$ in $d_0$ equal steps using $P(w)$. After the operation of §4 we will increase it back in $d_0$ steps using $Q(w)$ with identity transverse links. The following estimates use the same $s$ throughout. For any edge,
$$
 \begin{split}
  \mathbb E_s\big[
     |P_x(w)-A(e)P_y(w)A(e)^{-1}|^2
          + |f_{s,w}(\theta_x)-f_{s,w}(\theta_y)|^2\big]
          &\le C \mathbf1_{E_*}(e)\,d_e^2/w,\\
  \mathbb E_s |f_{s,w}(\theta_x)-f_{s,w'}(\theta_x)|^2
          &\le C\mathbf1_I(x)|w-w'|^2/\min(w,w')
 \end{split}                                                          \tag{8}
$$
for consecutive widths. The derivative of $f$ in either angle or width has absolute value at most $C/w$ and vanishes off a band of $s$-length at most $2w$. Integrate the derivative between the parameters and use Cauchy–Schwarz. The angle difference is at most $C d_e$. To compare axes in the first term, for any fixed $\theta$ the squared sine of the new angle has expectation at most $C w\sin^2\theta$. Also $\sin\theta_y |v_x-\operatorname{Ad}(A(e))v_y|\le C d_e$ by comparing imaginary parts and the angle difference. These estimates include the cases of central endpoints. Outside $E_*$ both fields agree across the edge as signs.

The sum of reciprocal widths along a run is at most $C d_0\ell$, since the step size is $O(1/d_0)=o(w_*)$. Using (5), (8) and the unchanged planar faces gives an expected cost per area for these two runs at most
$$
                  C\big(b\delta\ell/d_0+d_0 m^2\ell^3\big).             \tag{9}
$$
The time changes here are still on the closing link alone. The bounds are uniform for the full range of $m$.

## 4. Changing the axis and removing the transverse field

At width $w_*$ spend $d_1=\lceil b^{1/4}\rceil$ steps interpolating $A(e)$ to identity on every layer by $A_u(e)=\exp((1-u)\log A(e))$, $u=0,1/d_1,\ldots,1$. The time cost per area for these links is at most $C b m\langle L^2\rangle/d_1$. A spatial plaquette chord in the plane is at most its original chord plus $C\sum_{e\in p}L_e^2$. For this use the expansion of the product at zero with linear term scaled by $1-u$, comparing it to the expansion at $u=0$ in the path parameter. The quadratic remainder bound is uniform on the bounded log ball. Thus the planar cost per area is at most
$$
            C m d_1\big(\ell^2+b\langle L^{7/2}\rangle\big)             \tag{10}
$$
by $L\le\pi$. Both estimates are $o(\sqrt b/m^2)$ by (6).

For the closing link use an interpolation on the unit three-sphere between $p=P_x(w_*)$ and $q=Q_x(w_*)$. Use a single random vector $\zeta$ uniform in the real unit four-ball, common to all sites and all steps, and normalize
$$
           R_u(p,q)=(1-u)p+u q+u(1-u)|p-q|\zeta
$$
to a unit quaternion $T_u(p,q)$. Values at the finitely many possible zeroes of the denominator for a fixed configuration may be ignored since they have probability zero. The interpolation is constant for $p=q$. Uniformly over endpoints and parameters,
$$
 \begin{aligned}
 \mathbb E_\zeta |T_u(p,q)-T_u(p',q')|^2
                           &\le C(|p-p'|^2+|q-q'|^2),\\
 \mathbb E_\zeta |T_u(p,q)-T_{u'}(p,q)|^2
                           &\le C |u-u'|^2 |p-q|^2 .
 \end{aligned}                                                         \tag{11}
$$
Indeed $\mathbb E|R_u|^{-2}$ is uniformly bounded. Near either endpoint or for $|p-q|\le1/2$ the length has a fixed lower bound (one can use $u\le1/8$ or $u\ge7/8$). Otherwise the random vector has uniformly bounded density on a bounded set in four dimensions. Apply the normalization inequality with denominator $|R_u(p,q)|$ and the deterministic Lipschitz bounds on the unnormalized vectors.

The endpoints differ only on the active band, of probability at most $C w_*\mathbf1_I(x)$ in $s$. The expected closing-link time cost per area is at most $C b w_*\delta/d_1$. For the wrap plaquettes, first compare the $P$ endpoints in ordinary distance by removing the conjugation in (8). This costs at most $C L_e$ in chord, only when $y$ belongs to the active band, since other values are central. Use (11) in ordinary distance and then restore conjugation by $A_u(e)$. This last change also vanishes off that band at $y$. The result for the expected wrap cost per area is at most
$$
       C b d_1\left(
            \frac{\langle\mathbf1_{E_*}d^2\rangle}{w_*}
                  + w_* \langle\mathbf1_{E_*}L^2\rangle\right)
        \le C\sqrt b\left(m^2\ell^2\delta+\ell\,\delta^{3/7}\right).     \tag{12}
$$
In this estimate the factor $w_*$ and the use of the marked-edge moment in (6) both matter. At every $u$ the transverse links are the same on all compact layers, so the other compact plaquettes have zero cost. This completes the middle operation.

## 5. Final winding distribution

After the widening part of (9), the winding is $e^{\psi_x a}$ with $\psi_x=f_{s,w_0}(\theta_x)$ and all transverse links identity. Bound (2) holds for **every** $s$ by (5) and the fixed Lipschitz constant at this width. All the estimates (7), (9)–(12) and the time costs in §4 are $o(\sqrt b/m^2)$ in the specified range. Taking one choice of $s,\zeta$ with total cost at most twice the expected cost proves a deterministic assertion. There is no need to choose a smooth family of choices as the original slice varies.

At compact layer $i=0,\ldots,m-1$ change the site frame by $e^{-i\psi_x a/m}$, with $i$ an integer layer index. This distributes the angle over the $m$ compact links. The induced transverse links have chords at most $|\psi_x-\psi_y|$. Replace them by identity in one step. The extra temporal and spatial terms per area are at most $C b m\langle|\nabla\psi|^2\rangle$. This is negligible by (2). Site frame changes on a slice are absorbed by the incident time links. The flip $z$ throughout the path preserves every face cost. Distributing the additional closing sign by the layer-only gauge $e^{-i\pi a/m}$ gives $C_{\psi+\pi}$. This proves (2)–(3) with the same step counts for all admissible slices.
