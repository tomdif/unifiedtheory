# The Wave 28 sym19 Gaussian response on the whole momentum cube

25 December 2026 AST · Proof for review · [Route B Wave 28](mass_gap_swarm_20261221/route_b_affinity/WAVE28_OMEGA1_KERNEL_OPT_AND_0600_POLCHINSKI_LSI.md) · [Exact replay](scripts/wilson_sym19_zone.py) · [Record](data/wilson_sym19_zone.json) · [Comparison with the original matrix](scripts/wilson_sym19_direct.py)

## 1. Result and correction

Use the linearization of the 31-path polar map of Wave 28 at the identity, with unnormalized weights $1$ on the straight path, $1/10$ on each of the six single staples, $3/40$ on each of the 24 ordered double staples. Divide by $17/5$. Use pin strength $\alpha=19$. In a $2^4$ cell write $Q$ for this linearized block, $d$ for the ordinary face curl and
$$
       H=d^*d+19Q^*Q,\qquad B=19Q^*,\qquad C_0=B^*(H^+)^2 B .
$$
The plus denotes the Moore–Penrose inverse with the ordinary link metric. These are the Gaussian matrices in the [Wave 27 implementation](mass_gap_swarm_20261221/route_b_affinity/verify_wave27.py) called on the paths of [Wave 28](mass_gap_swarm_20261221/route_b_affinity/verify_wave28.py). For $k\in[-\pi,\pi]^4$ nonzero, let $P$ project off the coarse gauge direction. In the original site coordinates this direction has components $1-e^{ik_i}$. Then
$$
  \boxed{\displaystyle
   \|P C_0(k)P\|\le
       4-\frac{1}{62500}\sum_{i=1}^4\sin^2(k_i/4)<4,
       \qquad\sup_{k\ne0}\|P C_0(k)P\|=4 .}                         \tag{1}
$$
The supremum in Wave 28 §1A cannot be strictly below four, even with negative curvature in every direction, since zero is an accumulation point. The number $3.999997$ there is a sample maximum. The quantitative pointwise inequality (1) is the useful replacement. The least negative coefficient of $|k|^2$ is exactly $-445/131784$, attained to second order by two equal nonzero components in magnitude.

This is a Gaussian calculation. The value $1.039927$ for the projected one-loop coefficient in Wave 28 is a Richardson extrapolation, with no remainder bound in that calculation. The full finite values in its table at $L_c=2,3,4$ are below $44\log 2/(3\pi^2)$. The Block 1A procedure uses floating-point linear algebra and hard-codes the three abelian zeros at return. In particular, nonabelian commutators vanish in a one-dimensional Lie algebra, but the compact Wilson potential $1-\cos u$ still has a quartic term. [The periodic twist proof](WILSON_SYM19_ABELIAN.md) supplies the cancellation for this observable, building on Wave 26. The high-precision interval proof in a separate block does not certify the extrapolation. These distinctions matter before using the calculation for an interacting eigenfunction or through several scales.

## 2. Four-dimensional matrices

It suffices by reflection symmetry to take $0\le k_i\le\pi$. Use midpoint phases on the links. Set
$$
 t_i=\sin^2(k_i/4),\quad T=\sum_i t_i,\quad u_i=t_i(1-t_i),\quad U=\sum_i u_i,
 \qquad b_i=2\sin(k_i/2)=4\sqrt{u_i}.
$$
Then $P$ projects onto $b^\perp$. Use the 16 momenta $q=k/2+\pi e$ with $e\in\{0,1\}^4$. In each such block put
$$
 \begin{split}
   y_i&=\sin^2(q_i/2)=\begin{cases}t_i&e_i=0,\\1-t_i&e_i=1,\end{cases}
      &z_e&=\sum_i y_i,\qquad\lambda_e=4z_e,\\
   a_i&=2\sin(q_i/2),& d_i&=2(-1)^{e_i}\cos(q_i/2)=2\sqrt{1-y_i},\\
   g_{ij}&=\frac{7-3\sum_{l\notin\{i,j\}} y_l}{34},&
   J&=I-\sum_{i<j}g_{ij}(a_j \mathbf e_i-a_i\mathbf e_j)
                         (a_j \mathbf e_i-a_i\mathbf e_j)^t .
 \end{split}
$$
Here $\mathbf e_i$ is a coordinate unit vector. The four-by-four block of $Q$ and the fine curl square are
$$
          Q_e=\tfrac14\operatorname{diag}(d_i)J,\qquad
            (d^*d)_e=\lambda_e I-aa^t .
$$
Indeed the orthonormal fine plane wave on the cell has amplitude $1/4$. The two central links in direction $i$ give multiplier $d_i$ after the coarse midpoint phase is removed. The outward and return legs give the coarse difference $-i b_i$ before the signed path average. For direction $j\ne i$ this average gives $i\sin(q_j/2)$ times the total weight of paths using $j$, with an additional factor $(1+\cos q_l)/2$ when averaging the orders of $j,l$. Thus after removing the common $1/4$ the off-diagonal entry is
$$
      b_i a_j\frac{1/10+(3/10)\sum_{l\notin\{i,j\}}(1-y_l)}{17/5}
                         =b_i a_j g_{ij}.
$$
The diagonal follows from $Q_e a=b/4$ by telescoping and continuity. This derivation uses the linear polar projection on the tangent directions.

Let $M_e=Q_e Q_e^t$. For later use define the row-stochastic matrix $A_e$ by
$$
   (A_e)_{ij}=4g_{ij} y_j\ (j\ne i),\qquad (A_e)_{ii}=1-\sum_{j\ne i}4 g_{ij}y_j .
$$
The diagonal is multiaffine in the other three $y$'s. At their corners with $l$ ones it is $1-l(20-6l)/17>0$. By $J\operatorname{diag}(a)=\operatorname{diag}(a) A_e$, the symmetric $J$ has norm at most one, first for positive coordinates and then by continuity. Hence $\|M_e\|\le1/4$. Put
$$
      F_{ei}=[A_e^2(\mathbf 1-y)]_i,\qquad
      N_{eij}=(A_e^2)_{ij}/y_j\quad(i\ne j).                         \tag{2}
$$
This last expression is a polynomial since every path from $i$ to $j$ in two entries has a final off-diagonal transition into $j$. Both expressions are nonnegative. Direct multiplication gives
$$
           (M_e b)_i=b_i F_{ei}/4,\qquad
           (M_e)_{ij}=b_i b_j N_{eij}/64\quad(i\ne j).               \tag{3}
$$
All formulas extend to coordinate faces by continuity.

## 3. The longitudinal component of the minimum-norm lift

Use $w_e=T/z_e$, $W=\sum_e w_e$, $\lambda=4T$ and
$$
          X=\lambda I/19+\sum_e w_e M_e,\qquad Y=\sum_e w_e^2 M_e .
$$
Take a transverse coarse input $v$ and $f=H^+ Bv$. A solution of $H f=Bv$ exists since $\ker H\subseteq\ker Q$. Put $h=19(v-Qf)$. Then $d^*d f=Q^* h$ forces $b^t h=0$ and
$$
         f_e=\frac{Q_e^t h}{\lambda_e}+a c_e,
            \qquad v=\frac{Xh}{\lambda}+ b\sum_e c_e/4 .
$$
The first terms in each block are perpendicular to $a$. Thus $\lambda v=P X h$, determining $h$ uniquely on $b^\perp$. To realize the required sum of the $c_e$ choose their minimum $\sum_e\lambda_e |c_e|^2$, by Cauchy–Schwarz with equality for $c_e$ proportional to $1/\lambda_e$. Since $\sum 1/\lambda_e=W/\lambda$, we obtain
$$
     \lambda^2\|f\|^2
         =h^*Yh+\frac{16\lambda}{W}\frac{|b^t X h|^2}{|b|^4}.       \tag{4}
$$
In particular merely discarding all fine longitudinal components would miss a positive term.

Linearize the coarse square with $4\|P X h\|^2\ge 2 h^* Xh-\|h\|^2/4$, by completing a square. Set
$$
    L=(2X-I/4-Y)/\lambda,\quad p_i=u_i/U,\quad
    R_i=(X b)_i/b_i,\quad D_i=(L b)_i/b_i,\quad
    Z_{ij}=16 U L_{ij}/(b_i b_j)\quad(i\ne j).
$$
Quotients at zero components use the extensions in (3). Let $\Delta=\max_i R_i-\min_i R_i$. Subtracting the midpoint of this range in $b^t X h$ shows that the last term of (4), divided by $\lambda$, costs at most
$$
                    \frac{\Delta^2}{4 W U}\|h\|^2.                  \tag{5}
$$
There is a useful exact decomposition with $m=b/|b|$,
$$
  h^*Lh=\sum_i D_i |h_i|^2-
              \sum_{i<j} Z_{ij}|m_i h_j-m_j h_i|^2 .
$$
The sum of the squared minors is $\|h\|^2$ by orthogonality. Also $\sum_i p_i |h_i|^2\le\|h\|^2/2$. Indeed the numbers $m_i h_i$ sum to zero, so each modulus is at most half the sum of the moduli, which in turn is at most $\|h\|$. Consequently
$$
       h^*Lh\ \ge\
       \left(\min_i(D_i+p_i/16)-1/32-\max_{j\ne l} Z_{jl}\right)\|h\|^2.
                                                                    \tag{6}
$$

## 4. Three exact polynomials

Cauchy–Schwarz on the fifteen nonzero aliases gives $W\ge 1+225T/(32-T)$ since $\sum_e z_e=32$. Write $W_*=(32+224T)/(32-T)$. We verify the following rational inequalities on $[0,1/2]^4\setminus\{0\}$:
$$
 \begin{split}
           R_i-R_j&\le 11 T/40,\\
      D_i+p_i/16-1/32-Z_{jl}
          &\ge 1/10000+\frac{(11 T/40)^2}{4 W_* U}
                         \qquad(j\ne l).                            \tag{7}
 \end{split}
$$
By permutations one ordered pair suffices in the first inequality. In the second take $i=1$ and either $(j,l)=(1,2)$ or $(2,3)$. For clarity, by (3) these expressions have the following explicit formulas, with $a_e=(2z_e-T)/z_e^2$,
$$
 \begin{split}
       4(R_i-\lambda/19)&= F_{0i}+T\sum_{e\ne0}F_{ei}/z_e,\\
       16(D_i+p_i/16-2/19)&=
                  p_i+(F_{0i}-1)/T+\sum_{e\ne0}a_e F_{ei},\\
       16 Z_{jl}&= U\left(N_{0jl}/T+\sum_{e\ne0}a_e N_{ejl}\right).
 \end{split}                                                       \tag{8}
$$
No separate assumption about small momenta is needed.

Here is a reproducible sign check. For $e\ne0$, $z=z_e\in[1/2,4]$. Define
$$
  D(z)=7^{14}\mathsf T_{14}((9-4z)/7),\quad h_*=7^{14},\quad
  c=D(0),\quad d=-D'(0),\quad v=h_*(c+4d),
$$
where $\mathsf T_m(\cos x)=\cos(mx)$. Then $|D(z)|\le h_*$ on this interval. The polynomials
$$
              P_1(z)=(c-D(z))/z,\qquad
              P_2(z)=(c^2-D(z)(c+dz))/z^2
$$
are nonnegative there and give the bounds
$$
 \frac{P_1}{c+h_*}\le\frac1z\le\frac{P_1}{c-h_*},\qquad
 \frac{P_2}{c^2+v}\le\frac1{z^2}\le\frac{P_2}{c^2-v}.
$$
All denominators are positive. Use upper and lower sides in (8) according to the signs to make (7) harder. In particular $2z_e-T\ge0$. Clear positive constants in the first comparison. In the second multiply first by $16TU(32+224T)$, then clear constants. The result is one polynomial for each of the three tests. If $m_i$ are its coordinate degrees, substitute $t_i=x_i/(2+2x_i)$ and multiply by $\prod_i (2+2x_i)^{m_i}$. This establishes the sign on the whole cube by nonnegativity of the resulting coefficients, using continuity for the right endpoints. The sign at $T=0$ after clearing need not be strict.

| Inequality | Terms before substitution | Coefficients checked | Zero | Negative |
|---|---:|---:|---:|---:|
| Range of $R$ | 8,801 | 104,976 | 1 | 0 |
| $i$ in the pair | 17,511 | 256,036 | 5 | 0 |
| $i$ outside the pair | 17,533 | 256,036 | 5 | 0 |

By (4)–(7),
$$
     4\|PXh\|^2-\lambda^2\|f\|^2
                         \ge \lambda\|h\|^2/10000 .
$$
Since $W\le16$ and $\lambda\le8$, we have $\|X\|\le8/19+16/4<5$. Use $\lambda^2\|v\|^2=\|PXh\|^2\le25\|h\|^2$ for (1).

## 5. The sharp quadratic coefficient

As $T\downarrow0$ write $s_i=t_i/T$. Use (3), or expand $M_0$ directly to first order. Its diagonal is $1/4-t_i/4-2g(T-t_i)+O(T^2)$, $g=7/34$, and its off-diagonal is $2g\sqrt{t_i t_j}+O(T^2)$. For $e\ne0$ with $l$ ones the constant term of $M_e$ is diagonal, zero on a flipped axis and $[1-l(20-6l)/17]^2/4$ otherwise. Thus
$$
 L=A I+(g/2)\sqrt s\,\sqrt s^{\,t}
               -\operatorname{diag}(s_i)/16+O(T),\qquad
 A=\frac2{19}-\frac7{68}
       +\sum_{l=1}^3 {3\choose l}
         \frac{[1-l(20-6l)/17]^2}{8l}
           =\frac{8459}{263568}.
$$
Here $\sqrt s$ is the coordinatewise square root. The longitudinal correction (5) is $O(T)$ and the discarded square in §3 is $O(T^2)\|h\|^2$ since $X=I/4+O(T)$. Moreover $m=\sqrt s+O(T)$, and $\|PXh\|^2=(1/16+O(T))\|h\|^2$. Hence with $k=\epsilon\theta$, $|\theta|=1$,
$$
 \|P C_0(k)P\|=4+\epsilon^2
  \left[-4A+\tfrac14\max_{w\perp|\theta|,\ \|w\|=1}
                       \sum_i \theta_i^2 |w_i|^2\right]+O(\epsilon^4),
$$
where $|\theta|$ in the orthogonality condition denotes the vector of absolute components. The maximum is at most $1/2$ by the same argument as in (6), and equality is attained on $(1,1,0,0)/\sqrt2$ with $w=(1,-1,0,0)/\sqrt2$. On an axis it is zero. This proves the supremum claim and gives the $1/8$ directional difference in this model.

The independent [floating comparison](scripts/wilson_sym19_direct.py) checks both the unprojected Fourier blocks and the complete transverse response against the original 64-link matrices at 120 momenta. Maximum absolute errors on the test machine were below $5.1\cdot10^{-15}$ and $1.6\cdot10^{-14}$ respectively. Only the first command below is needed for the rational calculation.

~~~sh
python3 -B scripts/wilson_sym19_zone.py
python3 -B scripts/wilson_sym19_direct.py
~~~
