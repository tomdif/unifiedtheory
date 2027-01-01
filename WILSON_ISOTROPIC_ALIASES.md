# The transverse covariance for direction-dependent offsets

26 December 2026 · Proof for review · [Finite checks](scripts/wilson_isotropic_aliases.py) · [Data](data/wilson_isotropic_aliases.json) · [Lean algebra](UnifiedTheory/Audit/WilsonIsotropicAliases.lean)

## 1. What changes when the path law depends on the link

Consider the [isotropic paths in Route A MH1U §1.1](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1U_ISO4D_KILL_G2_AND_G1_REINSERTION.md). At an output link in direction $i$ choose the three coordinates **other than** $i$ independently with probabilities $(1/4,1/2,1/4)$ for offsets $(-1,0,1)$. Follow a uniform order of the nonzero offsets, take two $i$ links and return by the translated reverse path. Use the Wilson input and flat pin precision 12. Suppress the three identical colors.

In [the time-plane calculation §4](WILSON_RADIAL_DETERMINANT.md#4-computing-the-endpoint-trace) the offset and its order had the **same** law for every output direction. The combined connectors were a gradient. That step fails in the proposed extension in [MH1V §2.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1V_SUPERBLOCK_G1_INNER_AND_UNIFORM_COVARIANCE.md). For instance at $q=(\pi,\pi,0,0)$ in polarization $(1,-1,0,0)/\sqrt2$, the exact one-step inverse transverse Hessian has quadratic form
$$
 \boxed{\displaystyle \frac{319}{3456}\quad\text{versus}\quad
 \frac{396}{3456}\ \text{from the scalar recursion}.}                 \tag{1}
$$
**The rate $4^{-J}$ survives.** Below is a matrix proof with explicit constants. It also corrects how to propagate the radial determinant. This result concerns Gaussian fluctuations. An estimate of the response to a perturbation of the action leaves open what happens to the reference action itself.

## 2. Exact matrix calculation

Write $g_i(q)=e^{iq_i}-1$, $s_i=\sin^2(q_i/2)$, $S=\sum s_i$, $\omega(q)=4S$. Take $q\ne0$ and $k=q/2+\pi\ell$, $\ell\in\{0,1\}^4$, reduced modulo $2\pi$. Set
$$
 x_i=\sin^2(k_i/2),\quad c_i=1-x_i,\quad h_i=1+e^{ik_i},\quad e_i=1-e^{-ik_i},
 \qquad F(x,y)=1-\frac{x+y}{2}+\frac{xy}{3}.
$$
A hat removes the indicated indices, e.g. $F_{\widehat{ij}}=F(x_a,x_b)$ on the complementary pair. With link origins as phases and unitary Fourier transforms the linear observation has entries
$$
 Q_{ii}(k)=\frac{h_i}{4}\prod_{a\ne i} c_a,\qquad
 Q_{ij}(k)=-\frac{g_i(q)e_j}{16} F_{\widehat{ij}}\quad(i\ne j).        \tag{2}
$$
The double link contributes the diagonal. For the path to the offset, assign independent uniform priorities to the three possible steps. Conditional on priority $r$ of $j$, the expected phase before its step is $\prod_{a\ne i,j}(1-r x_a)$, integrating to $F_{\widehat{ij}}$. The oriented $j$ step including its chance of being absent contributes $e_j/4$. Its return multiplies the result by $1-e^{iq_i}$ after combination. Decimation contributes $1/4$. The derivative of the radial normalization does not change the tangent.

Telescoping gives $Q(k)g(k)=g(q)/4$. In particular $Q(k)^*$ takes transverse vectors into transverse vectors. On $g(q)^\perp$ let $I$ denote the transverse identity and use compressions throughout. For a field of transverse forms $D$, define
$$
 \mathcal L D(q)=\left.\sum_k Q(k)D(k)Q(k)^*\right|_{g(q)^\perp},
 \qquad D_0(q)=I/\omega(q),\qquad D_{j+1}= I/12+\mathcal L D_j .       \tag{3}
$$
This is precisely the inverse effective Hessian on the transverse space. Complete the quadratic form against a transverse linear functional on the last field, using the input and independent pin errors as variables. Every lifted functional kills the gauge directions. Its squared dual norm receives the Wilson contribution $I/\omega$ at the input and $I/12$ at each pin. Write $K_j=D_j^{-1}$ on the transverse space, zero on gradients. At $q=0$ the constant input can realize any constant output at zero cost, so $K_j(0)=0$.

In (1) both active $x_i$ equal $1/2$. If $m=0,1,2$ of the last two $k_i$ equal $\pi$, the squared norm of the lifted vector per alias is
$$
 \frac18\left(\tfrac12\mathbf1_{m=0}-\tfrac12 F(x_2,x_3)\right)^2
       =0,\ 1/128,\ 1/288
$$
respectively. The last two components vanish by cancellation. There are $4,8,4$ aliases and $\omega(k)=4(1+m)$. Thus the exact contribution above $1/12$ is $1/128+1/864=31/3456$. Omitting both connectors gives $1/32$.

## 3. A transverse contraction

For $S>0$ we prove
$$
 0\preceq\mathcal L I(q)\preceq
        \left(\frac14-\frac{13}{1728}S\right) I.                     \tag{4}
$$
Here are details allowing the coefficient to be checked. Set $S_i=\sum_{j\ne i}s_j$, $P_i=\sum_{j<k,\ j,k\ne i}s_j s_k$. Before projection,
$$
 \sum_k QQ^*=\operatorname{diag}\left(\tfrac14\prod_{j\ne i}(1-s_j/2)\right)
     +\frac{1}{1152}\operatorname{diag}(g)\,B\,\operatorname{diag}(g)^*,
$$
$$
 B_{ii}=174-10 S_i+P_i,\qquad
 B_{ij}=178-22(s_a+s_b)+6s_as_b,\qquad \{a,b\}=\widehat{ij}.           \tag{5}
$$
Indeed uniform alias averaging gives independent $x$ with $\mathbb E x_i=1/2$, $\mathbb E x_i^2=1/2-s_i/4$. The diagonal contribution to $B/1152$ is $\sum_{j\ne i}\mathbb E F_{\widehat{ij}}^2/8$. Off diagonal, use $h_i\bar e_i=-g_i$. The result for $B_{ij}/1152$ is
$$
 \tfrac14\mathbb E[c_a c_b F(x_a,x_b)]
 +\tfrac18\sum_{r\in\{a,b\}}\mathbb E(3/4-x_r/3)^2.
$$

For a unit transverse $v$, $y_i=\bar g_i v_i$ sums to zero. Subtract from $B_{ij}$ the quantity
$$
 178-22S+6\sum_{a<b}s_as_b + (22s_i-6s_i S_i)+(22s_j-6s_j S_j)
$$
without changing $y^*By$. The off-diagonal entries left are $6s_i s_j$. The diagonal entries are $-4+12S_i-5P_i-22s_i+6s_i S_i$. Bound each cross term by the two squares. As $S_i\le3$,
$$
 y^*By\le\sum_i(-4+12 S_i-5P_i-22s_i+12s_i S_i)|y_i|^2
 \le \frac{50}{3}\sum_i S_i|y_i|^2 .
$$
The loss from $1/4$ in the first diagonal is at least $7S_i/96$ by the arithmetic-geometric mean and the chord bound for $(1-S_i/6)^3$. Since $|y_i|^2\le4|v_i|^2$, the net loss is at least $(13/864)\sum_i S_i|v_i|^2$. Finally $s_i/S+|v_i|^2\le1$ by orthogonality of $v$ and $g/|g|$. Their product is bounded by one quarter their sum, so $\sum_i S_i|v_i|^2\ge S/2$. This proves (4).

## 4. Removing the pole

In fact
$$
             -\frac7{32} I\preceq\mathcal L D_0-D_0\preceq 0.         \tag{6}
$$
The upper bound follows from (4) and $\omega(k)\ge\omega(q)/4$. The lower bound follows from positivity when $S\ge8/7$. Suppose $S<8/7$. Keep only the principal alias $k=q/2$, now writing $z_i=x_i$, $u=\sum z_i$, $Z=\max z_i$, $r=Z/u$, $a=\sum z_i^2/u$. Thus
$$
 0<z_{\max}\le1/2,\qquad S=4u(1-a),\qquad
 u\le S/2\le4/7,\qquad a\le ru=Z .
$$
Take $q$ in the positive orthant by reflection. Change both the fine and coarse phases to link midpoints. Then $2Q=\operatorname{diag}(\sqrt{1-z_i})\,T$, with $T$ real symmetric,
$$
 T_{ii}=\prod_{j\ne i}(1-z_j),\qquad T_{ij}=\sqrt{z_i z_j}F_{\widehat{ij}}.
$$
For a unit transverse vector $v$ put $w_i=\sqrt{1-z_i}\,v_i$, $Y_i=\sqrt{z_i}w_i$. Now $\sum Y_i=0$ and $\|w\|^2=1-t$ with $t=\sum z_i |v_i|^2$.

**First bound.** We have $w^*Tw\ge(1-u-\delta)\|w\|^2$ with
$$
 \delta=\tfrac12 (2r-1)_+(1-r^2)u^2\le
                   \min\{u^2/8,(1-r)u^2\}.                          \tag{7}
$$
Indeed the constant part of $F$ contributes $-\sum |Y_i|^2$ off diagonal. Its linear part contributes exactly $\frac12\sum_i(u-2z_i)|Y_i|^2$ by summing over the omitted index. The quadratic part is bounded below by $-\frac13\sum_i P_i(z)|Y_i|^2$, dropping the positive squares on the two complementary indices for each pair. Here $P_i(z)$ sums the three pairwise products outside $i$. The latter loss is covered by the diagonal surplus $P_i(z)-\prod_{j\ne i} z_j$. This leaves $1-u$ and the linear part. As $w$ is orthogonal to $\sqrt z$, 
$$
 \sum |Y_i|^2\le \sum z_i(1-z_i/u)\|w\|^2\le u(1-r^2)\|w\|^2.
$$
This proves (7), using $(2r-1)(1-r)\le1/8$ for $r\ge1/2$.

**Second bound.** The same two-column orthogonality as in §3 gives
$$
 t\le \frac{u(1-a)}{2(1-Z)}\le u/2+u^2/4,\qquad t\le 3(1-r)u .          \tag{8}
$$
The first uses the transverse direction proportional to $\sqrt{z_i(1-z_i)}$ and $Z-a\le r(1-r)u\le u/4$. For the second, let $m$ attain $Z$. Then $|v_m|^2\le(u-Z)/(Z(1-Z))$. Bound $Z|v_m|^2$ by $2(u-Z)$ and all other contributions by $u-Z$.

The principal alias, divided by $1/\omega(q)$, contributes at least $(1-a)(1-u-\delta)^2(1-t)$ by Cauchy-Schwarz and (7). To prove (6) it therefore suffices to show
$$
 (1-u)^2t+2(1-u)\delta+\frac{a}{1-a}\le \frac32 u+u^2.               \tag{9}
$$
Indeed the total loss divided by $1-a$ is bounded by the left side plus $2u-u^2$, and $7\omega(q)/32=(7/2)u(1-a)$.

* If $r\le4/5$, the first two terms of (9) sum to at most $u/2$ by (7) and (8). Also $a/(1-a)\le4u/(5-4u)\le u(1+u)$ since $1+u-4u^2\ge0$ through $4/7$.
* If $r\ge4/5$, use the other bounds in (7) and (8) and $a\le ru$. After division by $u$ it suffices that
  $$
       \frac32+u-(1-r)(1-u)(3-u)-\frac{r}{1-ru}\ge0 .
  $$
  This is concave in $r\in[4/5,\min(1,1/(2u))]$. At $4/5$ it is concave in $u\in[0,4/7]$ and positive at both endpoints. At $r=1$ it equals $(1/2-u)(1+u)/(1-u)$ for $u\le1/2$. At $r=1/(2u)$ for $u\ge1/2$ use $(1-u)(3-u)\le2$ to obtain at least $u-1/2$.

## 5. Consequences at every depth

The norms below are suprema over nonzero momenta. By positivity, (4) contracts the uniform form norm by $1/4$. From (6) the first change is between $-13I/96$ and $I/12$. Hence
$$
 \boxed{\quad -13I/72\preceq D_J-D_0\preceq I/9,\qquad
     \|D_{J+n}-D_J\|_\infty\le(13/72)4^{-J} .\quad}                    \tag{10}
$$
For $J\ge1$, $D_J\succeq I/12$ and
$$
      \frac{\omega}{1+\omega/9} I\preceq K_J\preceq12 I,\qquad
      \|K_{J+n}-K_J\|_\infty\le26\,4^{-J}.
$$
The singularity of $D_0$ at zero causes no loss on differences.

For a flux in a plane $\pi$ use $E_\pi$ for the compression of its two-direction projection to the transverse space. The affected directions are precisely those two. By the aligned [determinant identity (4)](WILSON_RADIAL_DETERMINANT.md#2-the-cancellation-for-a-general-aligned-history) and the same fixed-depth trace limit,
$$
 C_J^\pi=\frac3{32}\left\langle\operatorname{tr} K_J H_J^\pi\right\rangle,\qquad
 H_J^\pi=\sum_{h=0}^{J-1}16^{-h}\mathcal L^h(E_\pi/12).              \tag{11}
$$
Here $C_J^\pi$ multiplies $c\Theta^2$ for the change from polar to the normalized radial rule with $c=\eta^2/(1+\eta^2)$. The flux alignment follows by averaging $\exp(\pm 2i\theta)$ over the partner offset. The trace-limit argument uses only finite ranges at fixed depth, gauge equivariance and the action of doubling on constant fields, all unchanged. The source in (11) must start **with** the mask before propagation, since the matrices mix directions. All planes agree on cubes by permutation symmetry, and in the infinite-volume trace integral. For periods of different lengths one has covariance under simultaneous permutation of axes and lengths. With $\|H_\infty^\pi-H_J^\pi\|\le(16/189)64^{-J}$ and $\|H_J^\pi\|\le16/189$, 
$$
 |C_\infty^\pi-C_J^\pi|\le\frac9{32}\frac{16}{189}
                \left(26\,4^{-J}+12\,64^{-J}\right)\quad(J\ge1).
$$
This bounds the change of a one-loop coefficient. It supplies no lower bound on a physical excitation energy.

## 6. Checks

The [replay](scripts/wilson_isotropic_aliases.py) uses the 79 paths themselves, including oriented links on both returns. It tests (2), the gradient identity and (5) with exact rational complex arithmetic. The [Lean file](UnifiedTheory/Audit/WilsonIsotropicAliases.lean) checks finite algebraic steps. The analytic argument is for review.

