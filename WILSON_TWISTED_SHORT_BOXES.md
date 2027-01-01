# Small physical rectangles with all center backgrounds

26 December 2026 · Conditional proof for review · [Twisted limits and conventions](WILSON_TWISTED_TRACE_LIMIT.md) · [Ordinary small boxes and terminal comparison](WILSON_RADIAL_SHORT_BOXES.md) · [Gaussian normalization](WILSON_SYM27_REFINED_TRACE.md)

## 1. Two ranks, two different bounds

Assume the analytic hypotheses of the first two links, including the estimates leading to their integral comparisons. Use the same bare scale prescription and subtract the actual common infinite-volume pressure. Write $\omega$ for the alternating four by four matrix of center bits over $\mathbb F_2$. For spatial lengths $sX_i$ and time $sL$ put
$$
 F_\omega(s,X,L)={\cal Z}_{\omega,u}(sX,sL),\qquad
 \beta=\kappa\log_2(1/s),\qquad \kappa=11\log 2/(3\pi^2).
$$
Take $s\downarrow0$ and $X,u$ in compact subsets of their domains. Write $Xj=(X_i j_i)_i$, $j/X=(j_i/X_i)_i$, $V_X=\prod X_i$. For a nonzero four-bit character $\chi=(\rho,\tau)$ set
$$
 \begin{split}
 C_\rho(X)&=\frac{V_X}{\pi^2}\sum_{j\in\mathbb Z^3\setminus\{0\}}
                         \frac{(-1)^{\rho\cdot j}}{|Xj|^4},\\
 H_\chi(X,L)&=e^{L C_\rho(X)}
       \prod_{j\in\mathbb Z^3}
       \left(1-(-1)^\tau
                 e^{-2\pi L |(j+\rho/2)/X|}\right)^{-2}.
 \end{split}
$$
When $\rho=0$ the factor at $j=0$ is $1/4$.

* If $\operatorname{rank}\omega=2$, for $L$ on any positive compact interval there is a $c>0$ such that
  $$
        \boxed{F_\omega(s,X,L)
          =2\prod_{\chi\in\operatorname{row}\omega\setminus\{0\}}
                               H_\chi(X,L)\,(1+O(\beta^{-c})).}          \tag{1}
  $$
* If $\operatorname{rank}\omega=4$, for each fixed $L_0>0$ there are $c_0,c_1>0$ such that
  $$
        \boxed{F_\omega(s,X,L)\le e^{-c_1\beta},\qquad
                L_0\le L\le c_0\beta/\log\beta .}                     \tag{2}
  $$
  In particular this is a whole interval of clocks whose upper endpoint increases. The fixed small constant $c_0$ matters.

In rank zero the ordinary trace on $X=(1,1,1)$ instead satisfies
$$
 F_0(s,\mathbf 1,L)= e^{3L C_0(\mathbf 1)}
           \beta^{3/2} A(L)\log\beta\,(1+O(1/\log\beta))                \tag{3}
$$
for fixed $L>0$ with $A$ from [the ordinary small box](WILSON_RADIAL_SHORT_BOXES.md#1-conclusions-in-units-of-2n-ticks). In particular the rank-two twist free energy on that cube contains a $\log\log\beta$ term in addition to $\tfrac32\log\beta$ and a bounded term. None of these asymptotics apply at fixed $s$ and diverging spatial sizes.

## 2. Normalization and a bound before division by a twisted integral

For each fixed set of physical periods, first use the original tick unit $2^{-n}$. Stop at $j=n-k$ with $k$ fixed while $n$ increases. On exactly divisible boxes let $N_1,N_2,N_3,S$ be the integer terminal periods, $W=N_1N_2N_3S$, $m_*=\min(N_1,N_2,N_3,S)$, $b=b_j$. Let $S_\omega$ be the terminal sum of $1-\sigma_p\operatorname{Re}U_p$. Denote the original bare integral by $Z_\omega$, and by $I_\omega$ the integral of the regular terminal density
$$
       \exp[-b A_j-D_j-\sum f_{j,y}]
$$
on all signed face chords below the fixed sufficiently small threshold of [the terminal comparison §2](WILSON_RADIAL_SHORT_BOXES.md#2-the-radial-integral-on-short-terminal-periods). Use the lift of [the twist argument §2](WILSON_TWISTED_TRACE_LIMIT.md#2-a-lift-giving-one-flux-at-every-scale) in all cover evaluations. With the same $K_j$ for every background at the given volume, $m_*$ above a fixed constant and $b$ sufficiently high, the estimates **before the final division** in that comparison give
$$
 \begin{split}
     Z_\omega/K_j &\ge e^{-\mathcal E} I_\omega,\qquad
              \mathcal E=CW(e^{-c b}+e^{-c m_*}),\\
     Z_\omega/K_j &\le e^{\mathcal E}
                      (I_\omega+e^{CW-c b}),\\
     Z_\omega/K_j &\le e^{\mathcal E+CW-c b\,\inf S_\omega}.          \tag{4}
 \end{split}
$$
Indeed the last comparison sums the terminal masks at cost $O(W)$ in log, using the lower bound $c(S_\omega+|\Gamma|)$ for the exterior action. The middle comparison charges at least a fixed positive price to a nonempty mask or a chord outside the fixed domain. The first uses only empty marks. The lift preserves the local fluctuation estimates even when the patch radius larger than an embedded chart has to be discarded at cost $O(e^{-c m_*})$ per site. The covering-space constant and estimates are applied with the original witness choices. In particular (4) makes no assumption that a rank-four integral has an identity neighborhood.

Write
$$
 P_j=-3\log(2\pi^2)+\tfrac92\log(2\pi/b)+3\bar g-3\bar h ,
$$
in the notation of [the common term](WILSON_SYM27_REFINED_TRACE.md#5-a-common-bulk-term-rounding-and-the-perron-eigenvalue). Here $\bar g,\bar h$ are normalized torus averages of the functions used in §5 below. The bulk subtraction needed in (4) is
$$
 \log K_j+WP_j-16^j W f^\infty_{B_n}
                         =O(W b^{-4\nu-4\delta}\log b)                 \tag{5}
$$
for any sufficiently small fixed $\nu>0$ and a sufficiently small $0<\delta<\nu/16$. Indeed the ordinary estimate at $y=\infty$ in [the two temperature ranges §3, item 2](WILSON_RADIAL_SHORT_BOXES.md#3-from-the-terminal-integral-to-the-two-temperature-ranges) can be taken at an auxiliary length $\asymp 2^j b^\nu$ in fine ticks. Both terms per original site are independent of that auxiliary length. This is also why one can use (5) below when the actual terminal spatial size is **fixed**. Formula (3) follows from (5) and the ordinary integral formula (13) of the common-term calculation, using $2^k s\asymp\beta^\nu$ and the clock estimate for $b$ in §6.

We will also use
$$
             \log F_0(s,X,L)\le C_{L_0}(L+\log\beta)
                            \quad (L\ge L_0>0).                      \tag{6}
$$
For a spatial cube of size $s$ the same calculation at $L=\log\beta$ gives $O(\log\beta)$ in log. This clock lies inside the range of (13) and the error from (5) tends to zero. The largest eigenvalue in units of $s$ ticks of physical time after bulk subtraction is therefore at most $e^C$. Use the positive trace at fixed $L_0$ for the remaining sum. For general $X$ decrease each spatial length to a common lower bound times $s$ and use separate monotonicity of the **ordinary pressure per volume** from the lattice. The volume ratio is bounded. Changing the argument of $\beta$ by a fixed factor only costs $O(1)$ in $\beta$.

## 3. Holonomies at zero and small curvature

Use ordinary periodic variables with the signs on the simultaneous seams. For the signed flat equations four holonomies $h_i$ based at zero must obey
$$
                  h_i h_l=(-1)^{\omega_{il}} h_l h_i .                \tag{7}
$$
Conversely use identity links except for $h_i$ on every positive crossing of seam $i$. This gives a signed flat representative $R$. All solutions with these based holonomies are equivalent by a gauge transformation fixed at zero. One way to see this is to transport from the base by the ordered coordinate paths in the fundamental box. For each edge compare the two resulting paths by adjacent face exchanges. A crossing edge extracts the loop at the base. The products of prescribed face signs are the same as for $R$. Without exact flatness, if the largest signed chord is $\epsilon$, each exchange costs at most $\epsilon$ in quaternion norm. The fundamental rectangles also give (7) with error at most $N_i N_l\epsilon$ where $N_4=S$. Writing $D=\max_i N_i$, this proves an $O(D^2\epsilon)$ comparison of each link in the tree gauge with its seam value or identity. For the latter comparison one may move an entire crossing path to the base on coordinate rectangles within the other coordinate ranges, without crossing their seams.

Choose $a,b'$ with $\omega_{ab'}=1$. Two anticommuting unit quaternions are orthogonal pure imaginary units. Quantitatively if $h=x+v,\ k=y+w$ have $\|hk+kh\|\le\eta$, conjugation by $k$ gives $2|x|\le\eta$ and similarly $2|y|\le\eta$. The scalar equation bounds $|v\cdot w|$ by $O(\eta)$. By orthogonalization and conjugation the pair is within $C\eta$ of $\mathbf i,\mathbf j$. Now the simultaneous eigenspaces of conjugations by $\mathbf i,\mathbf j$ on the quaternions are the four real lines generated by $1,\mathbf i,\mathbf j,\mathbf i\mathbf j$. The other two holonomies have to be
$$
           h_l=\pm\mathbf i^{\,\omega_{b'l}}\mathbf j^{\,\omega_{al}}
$$
up to $O(\eta)$ if all the relations have that accuracy. This follows by projecting off the three wrong lines. The last relation is compatible for small $\eta$ exactly when
$$
         \omega_{il}=\omega_{ai}\omega_{b'l}
                            +\omega_{b'i}\omega_{al}\quad\text{for all }i,l.
$$
This is the rank-two condition. The remaining simultaneous stabilizer is $\{\pm1\}$ and cannot identify the two independent signs. There are exactly four gauge orbits in rank two. All configurations with $D^2\epsilon$ sufficiently small lie within $O(D^2\epsilon)$ in maximum link norm of one of them up to gauge. These four orbits have a fixed separation at the level of holonomies modulo simultaneous conjugation.

Here is an estimate in rank four **uniform in the time length at fixed spatial sizes**. Denote the spatial matrix by $M$ and the temporal bits by $a$ from now on. Necessarily $M$ has rank two and $a\notin\operatorname{im}M$. Indeed if $a=Mv$, simultaneous elimination of the last row and column preserves the spatial rank. In three directions the same holonomy argument gives two separated orbits. Multiplying the spatial holonomies by $(-1)^{a_i}$ exchanges them. In detail a simultaneous conjugation realizing a choice of signs on the anticommuting pair is unique modulo the center and can be taken as a product of the pair. It gives precisely the sign vectors in $\operatorname{im}M$ on all three loops.

If all signed face chords are sufficiently small depending only on the spatial sizes, label each time slice by its nearby orbit. Compare the three loops based at the same spatial vertex on consecutive slices by the time link at the vertex. The cost is at most $N_i\epsilon$ on loop $i$ by sweeping a strip of temporal faces. Away from the closing the labels are unchanged. At the closing there is the extra sign vector $a$, requiring the opposite label. This is impossible. Consequently, if the spatial periods belong to a fixed finite range and are sufficiently large for the lattice conventions,
$$
       \inf S_\omega\ge c_*>0\quad\text{in rank four for all }S,        \tag{8}
$$
since a face of chord $\epsilon$ costs $\epsilon^2/2$. No growth of this constant with the spatial side is asserted.

## 4. The transverse integral in rank two

Here $N_i,S$ are comparable to $R_*=2^k s\asymp \beta^\nu$. As in the ordinary small-box calculation take $\epsilon=b^{-1/2+1/50}$. First choose all the fixed polynomial powers in the estimates and then take $\nu>0$ sufficiently small. In particular $W(1+\log b)=o(b\epsilon^2)$. Product caps of radius $c/\sqrt b$ about any signed flat representative give $I_\omega\ge\exp[-CW(1+\log b)]$. Thus (4), the exterior coercivity and the regular estimates allow restriction to maximum signed chord $\le\epsilon$ and replacement of the exponent by $-b S_j^+$ up to log cost $O(b^{-c})$. Here $S_j^+$ is the positive regular reference on the lifted fields. Its three-insertion remainder and the two-insertion lower orders cost at most $C W(b\epsilon^3+\epsilon^2+b^{1-P})$ in total as in [the short-box calculation §3](WILSON_RADIAL_SHORT_BOXES.md#3-from-the-terminal-integral-to-the-two-temperature-ranges). The estimates use small **signed** chords, since those are the face chords on the lift.

In a chart at one representative $R$ write
$$
 U_{xy}=g_x \exp(A_{xy}) R_{xy}g_y^{-1},\qquad
 D_R^*A=0,\qquad (D_R\xi)_{xy}=\xi_x-\operatorname{Ad}(R_{xy})\xi_y .
$$
Use unnormalized Euclidean norms on algebra components. The adjoint system is flat. Its three real color directions have characters $\chi$ exactly the nonzero members of $\operatorname{row}\omega$, as seen by conjugating the three imaginary basis elements by the seam values. Use the frequencies
$$
       p_i=2\pi(l_i+\chi_i/2)/N_i\pmod {2\pi},
       \qquad l_i\in\mathbb Z/N_i,\qquad
       \lambda(p)=4\sum_i\sin^2(p_i/2) .
$$
Trivialize on the cover to get the diagonal eigenvalues $\lambda(p)$ of $D_R^*D_R$. They are at least $c/D^2$ and the derivative of the chart in the gauge and transverse variables at zero has least singular value at least $c/D$. The product maps in local gauge coordinates have uniformly bounded second derivative in the Euclidean norms, by bounded incidence. For example on a ball of radius $c'/D$ the change of derivative is at most half the smallest singular value. The usual inverse iteration after multiplying by the inverse derivative covers the image ball of radius $c''/D^2$. Thus §3 covers the restricted domain with $\|A\|_2\le\operatorname{poly}(D)\epsilon$.

The chart on these small transverse fields is one-to-one with $g$ counted modulo the constant center. Indeed any gauge identifying two such fields nearly fixes the two designated holonomies at the base up to $O(D\max\|A\|_2)$. A quaternion nearly commuting with both $\mathbf i,\mathbf j$ lies within a constant times that error of $\{\pm1\}$, by the two orthogonal decompositions. Propagate along tree paths to control all vertices with at most $O(D)$ link errors each. After removing the common sign the Euclidean gauge norm is $\le\operatorname{poly}(D)\epsilon$, inside the injectivity ball. Distinct orbits cannot meet by holonomy separation. Conversely a transverse ball of radius $c\epsilon$ lies in the restricted domain.

With Lebesgue measure on transverse coordinates and unnormalized Riemannian gauge volume the Jacobian at zero is $\sqrt{\det D_R^*D_R}$. At the small fields above the log change is bounded by $\operatorname{poly}(D)\epsilon$ by the singular value bound and the dimension. The total gauge factor on one orbit is $(2\pi^2)^W/2$. The link Haar probability gives $(2\pi^2)^{-4W}$. This uses the full vertex gauge group because there is no continuous stabilizer.

Trivializing the signed flat field on the cover shifts the flat Hessian to precisely these frequencies. In particular a path going around a period acts by the corresponding adjoint sign. The transverse Hessian has determinant $\lambda(p)^3\det M_\perp(p)$ at each frequency and color, with the same uniformly positive compression on the curl range as in [the regular calculation §3](WILSON_SYM27_REFINED_TRACE.md#3-gaussian-determinant-and-variation-with-the-homogeneous-columns). These are real-space determinants computed by complexification, with no additional doubling for conjugate frequencies. The path moment bounds give Taylor error at most $\operatorname{poly}(D)b\epsilon^3$ on this chart, by summing the bounds on three derivatives of the transported products. The missing Gaussian tail outside the inner ball is bounded by $\exp[CW-c b\epsilon^2/D^2]$ relative to the whole Gaussian, by the smallest Hessian eigenvalue. The choices of $\nu$ make the log errors $O(b^{-c})$.

Put $g(p)=-\tfrac12\log\det M_\perp(p)$. Multiplying these factors for $9W$ transverse directions, $3W$ gauge directions and four orbits gives
$$
 \frac{Z_\omega}{K_j}
  =2(2\pi^2)^{-3W}(2\pi/b)^{9W/2}
     \prod_{\chi\ne0\ {\rm in}\ \operatorname{row}\omega}
         \prod_{p\ {\rm of}\ \chi}\frac{e^{g(p)}}{\lambda(p)}
                                  \,(1+O(b^{-c})).                   \tag{9}
$$
In particular retaining four orbits but omitting the order-two stabilizer would double every magnetic state count.

## 5. Shifted determinants

Allow $N_i=R_* X_i,\ S=R_* L$ with $X$ in a fixed positive compact set and $L\ge L_0$. In the following **determinant calculation alone** $L$ need not be bounded above, and $R_*$ may be a sufficiently large constant. The bound $|\widehat g(j)|\le C(1+|j|)^{-6}$ in [the smooth compression argument](WILSON_SYM27_REFINED_TRACE.md#32-the-smooth-compression) gives
$$
         \sum_{p\ {\rm of}\ \chi}g(p)=W\bar g+O_{L_0}(L/R_*^2).
$$
Here all shifted frequencies are included, so no deleted mode needs an adjustment. For a fixed spatial momentum $p'$ put
$$
       h(p')=2\operatorname{arsinh}
                  \sqrt{\sum_{i\le3}\sin^2(p'_i/2)} .
$$
Factor $2\cosh h-2\cos p_4$ over the $S$ roots of $z^S=(-1)^\tau$ to obtain
$$
             \prod_{p_4}\lambda(p)
                   =e^{S h(p')}(1-(-1)^\tau e^{-S h(p')})^2 .
$$
The spatial Fourier estimate $\widehat h(j)=-1/(\pi^2|j|^4)+O(|j|^{-6})$ for $j\ne0$ in [the scalar calculation](WILSON_SYM27_REFINED_TRACE.md#33-the-scalar-part-at-growing-aspect) gives
$$
           S\sum_{p'} h(p')=W\bar h-L C_\rho(X)+O(L/R_*^2).
$$
Indeed the shifted grid sum retains frequencies $(N_i j_i)_i$ with sign $(-1)^{\rho\cdot j}$. In the thermal factors replace $S h(p')$ by $2\pi L|(j+\rho/2)/X|$ in the principal zone. At a nonzero shifted index of magnitude $r=|j+\rho/2|$, the log error is bounded by
$C L r^3 e^{-cLr}/[R_*^2(1-e^{-cLr})]$ since the dispersion differs from the norm by $O(|p'|^3)$ and is bounded below by $c|p'|$. The zero index when present is exact. Extending the product to all indices costs an exponential tail. Thus
$$
 \log\prod_{p\ {\rm of}\ \chi}\frac{e^{g(p)}}{\lambda(p)}
                = W(\bar g-\bar h)+\log H_\chi(X,L)
                                    +O_{L_0}((1+L)/R_*^2).          \tag{10}
$$
This and (5) prove (1) for the chosen terminal grids. The products and sums in its leading term and their first derivatives in $X,L$ converge locally uniformly by the indicated absolute majorants. The possible temporal minus sign at a spatial zero contributes exactly $\log(1/4)$.

## 6. Two choices of stop and passage to arbitrary lengths

In rank two choose $k=\lceil\log_2(\beta^\nu/s)\rceil$. Then $b=b_j$ tends as $n\to\infty$ to $t_k=\kappa k+O(1+\log k)=\beta+O(\log\beta)$ by [the scale prescription](WILSON_DYADIC_SCALE.md). The large-$b$ estimates are uniform for all sufficiently large $n$ at each small $s$. Round each physical length to adjacent multiples of $2^{-k}$, so each of $X,L$ changes by $O(\beta^{-\nu})$. Equations (4), (5), (9) and (10) therefore give (1) at both rounded rectangles in the limit. In each direction the multiplicative return estimate in [the twisted limit §4](WILSON_TWISTED_TRACE_LIMIT.md#4-real-lengths-and-positivity) gives for $r<t<t'$ with other periods fixed
$$
 \log F_\omega(t)\le(1-\theta)\log F_\omega(t')
                      +\theta\log F_0(r),\qquad
             \theta=(t'-t)/(t'-r) .                                 \tag{11}
$$
Here the argument denotes whichever length is varied, and the axis-dependent trace at $r$ has been bounded by the ordinary one. Use $r=t/2$ throughout. Extend the upper bound from the larger rectangle by decreasing the lengths in turn. For the lower bound increase from the smaller one and solve (11) for the later value. By (6) the total rounding error in log is $O(\beta^{-\nu}\log\beta)$ in addition to variation of the main term. This proves (1), reducing $c$ if necessary. The argument uses no monotonicity of the twisted pressure.

In rank four take instead $k=\lceil\log_2(R_0/s)\rceil$ for a **fixed** large $R_0$. Round all physical lengths up to the next grid point, allowing equality. The spatial periods now lie in a fixed finite range, $W\le C_{R_0}L$ and $b\to\beta+O(\log\beta)$ in the same sense. Apply the last line of (4), (5), (8) and $|P_j|\le C(1+\log b)$. After passing to the limit this gives at the rounded rectangle
$$
                       \log F_\omega\le -c_{R_0}\beta+
                                          C_{R_0}L\log\beta .
$$
Fix $c_0$ in (2) sufficiently small. Decrease the periods by (11) using (6). Each $1-\theta$ is bounded away from zero, and the additive cost $O(L+\log\beta)$ is $o(\beta)$ uniformly on the interval in (2). This proves (2). The fixed stop is essential to this use of the crude entropy bound. It also illustrates why a relative Laplace approximation in the rank-four backgrounds is unnecessary for the upper estimate.

There are 35 backgrounds of rank two and 28 of rank four. Indeed $M=0$ gives seven nonzero rank-two choices of $a$, and each of the seven nonzero $M$ gives four choices of $a$ in its image and four outside. The oscillator factors arise only in the first 35. The remaining rank-zero background is the ordinary one.

