# How much of a known gap does the one-link test recover?

31 December 2026 · Solvable $SU(2)$ control · [Advancing cut](WILSON_SHIFT_FLOW.md) · [Single-link transfer estimates](WILSON_GLN_QUATERNIONS.md#2-the-wilson-operator) · [Quadrature](scripts/check_wilson_shift_loops.py) · [Record](data/wilson_shift_loops.json)

The [extension to two refining spatial circles](WILSON_SHIFT_RECTANGLES.md#5-a-test-with-a-known-answer-and-refining-spatial-circles) also gives an exact comparison of four different observations.

## 1. Two loops and a physical clock

Take two independent periodic $SU(2)$ Wilson cylinders. Each has one spatial site and one spatial link that begins and ends at that site. The two time circles have equal length $L=PD=2n$ ticks, and a time step is $1/D$ physical units. Exchange the two cylinders by $H$. On each cylinder the action in the Boltzmann weight has terms
$$
       \beta\Re(x_i g_i x_{i+1}^{-1}g_i^{-1})
$$
with spatial holonomy $x_i$, temporal link $g_i$, and normalized half-trace $\Re$. Take $\beta=\theta D$ with fixed $\theta>0$. The number of spatial links per slice is always $M=2$. There is no interaction between the cylinders and no spatial continuum limit here.

For the [one-link test (2)](WILSON_SHIFT_FLOW.md#1-result-and-missing-estimate), let $d_{i,k}=\mathbb E_0(U_{i,k}-U_{i,k}^*)^2/2$, $m_{i,k}=\mathbb E_0 U_{i,k}^2$, with $k=0,1$. Redraw the old spatial link given every other link including both incident temporal links. The identity of the two cylinders makes their order immaterial. We obtain
$$
 \boxed{\displaystyle
  \lim\frac{-\log(1-\chi)}{P}=\frac{3}{2\theta},
     \qquad
  \lim\frac1P\sum_{i=1}^{n-1}\sum_{k=0}^1\frac{d_{i,k}}{m_{i,k}}
       =\frac{3}{4\theta}.}                                        \tag{1}
$$
These joint limits hold as $P,D\to\infty$ and hence also for the ordered upper and lower limits. The first number is the actual gap of the limiting transfer Hamiltonian. The second is a lower bound obtained by ordinary conditional resampling.

## 2. Spectrum and the spacing limit

Use $w(s)=\int e^{s\Re x}\,dx$ for Haar probability. Put $K_\beta(x,y)=e^{\beta x\cdot y}/w(\beta)$ in quaternion coordinates and let $Q$ be its conjugation average in the second argument. On class functions the orthonormal characters $\psi_l$ of dimension $l+1$ diagonalize $Q$ with eigenvalues
$$
 r_l=\int K_\beta(1,x)\frac{\psi_l(x)}{l+1}\,dx,\qquad
 r_0=1,\quad 0<r_l\le r_1^l.
$$
The [quaternion calculation](WILSON_GLN_QUATERNIONS.md#3-main-proof-steps) proves the coefficient bound. In detail $\psi_l(x)=\sin((l+1)t)/\sin t$ at class angle $t$. Haar class measure is $(2/\pi)\sin^2t\,dt$, so orthonormality and completeness reduce to the sine series. Orthogonal nonclass functions are killed by the projection.

Under $K_s(1,x)\,dx$, $u=s(1-\Re x)$ has density proportional to $e^{-u}\sqrt{u(2-u/s)}$ on $[0,2s]$. Dominated convergence gives $\mathbb E u\to3/2$ and bounded moments of every fixed order as $s\to\infty$. Expanding the character for fixed $l$,
$$
 \frac{\psi_l(x)}{l+1}
       =1-\frac{l(l+2)}3(1-\Re x)+O_l((1-\Re x)^2).
$$
Consequently $-D\log r_l\to l(l+2)/(2\theta)$. The two-loop eigenvalues are products of the one-loop eigenvalues. The positive-time powers converge strongly on the tensor product of the class spaces by dominated convergence of the diagonal multipliers. The limiting energy list has a unique zero and smallest positive value $3/(2\theta)$. For example, for $\theta=1$ the lattice gap is asymptotic to $3/(2D)$ and the physical gap is its product with $D$. This is an explicit way a mass can survive the time-spacing limit in this model.

Write $r=r_1$ and $Z_j=\sum_{l\ge0}r_l^j$. The trace of the exchange times the two-loop transfer at length $L$ is $Z_{2L}$, while the ordinary trace is $Z_L^2$. The geometric bound gives
$$
          1-\chi=1-Z_{2L}/Z_L^2=2r^L+O(r^{2L}).
$$
This proves the first limit in (1).

## 3. The score far from the anchor

Let $(a,b)$ denote the anchors, $(x,y)$ the two current cut holonomies and $\psi=\psi_1=2\Re$. At $k=0$ the incoming weight is $A=Q^i(a,x)Q^i(b,y)$, and at $k=1$ the first power is $i+1$ instead of $i$. Both formulas follow from independence and gauge projection when the new link is kept in the old frame. Write $B$ for the weight with $a,b$ interchanged.

Consider all positions with $i\ge i_0=\lceil D\sqrt P\rceil$ and $i<n$. For large $P$ this interval is nonempty. For $t=i,i+1$ the character expansion gives
$$
     Q^t(a,x)=1+r^t\psi(a)\psi(x)+O_{C^1}(r^{2t}).
$$
Indeed the sup norm of $\psi_l$ is at most $l+1$ and its gradient norm is at most $l(l+1)$ by the finite sum of phases at the class angle. The sum of the resulting polynomial weights times $r^{lt}$ over $l\ge2$ is $O(r^{2t})$ when $r^t\le1/2$. In particular, uniformly over the stated positions,
$$
     F=\frac{1-B/A}{r^i}\longrightarrow
     G=(\psi(a)-\psi(b))(\psi(x)-\psi(y))                          \tag{2}
$$
in $C^1$ since $r\to1$ and $r^{i_0}\to0$. The positive-part score satisfies $U=r^i F_+$ exactly.

## 4. An actual link redraw

Name the moving old coordinate $x$, interchanging labels if needed. Express its two neighbors $u,v$ in the frame of $x$ using the actual temporal links. Their interaction with $x$ is proportional to $K_\beta(u,x)K_\beta(x,v)$. On the moving cylinder the remaining factors in the ordinary density of $(a,u,x,v)$ are $Q^{i-1}(a,u)Q^{L-i-1}(v,a)/Z_L$. On the other cylinder the density of $(b,y)$ is $Q^t(b,y)Q^{L-t}(y,b)/Z_L$ with $t=i$ or $i+1$. These formulas follow by Haar changes of frame at both neighbors. The independent redraw $x^*$ given $u,v$ has density proportional to $e^{\beta (u+v)\cdot x^*}$.

By §3 the combined density, including the redraw, is $1+o(1)$ **relatively and uniformly** against the following probability measure. Use independent Haar $a,b,y,x$, two independent draws $u,v$ from $K_\beta(x,\cdot)$ given $x$, and the same conditional redraw $x^*$ given $u,v$. Hence one can compute nonnegative expectations under this last law with relative error $o(1)$. This relative estimate is needed since the redraw loss itself tends to zero. In this law
$$
       \mathbb E G_+^2=\tfrac12\,\mathbb E G^2=2,
        \qquad m_{i,k}=r^{2i}(2+o(1)).                            \tag{3}
$$
Here $\psi$ has mean zero and second moment one.

Write $R(s)=w'(s)/w(s)$, so $s(1-R(s))\to3/2$. Given $u,v$ the two old-link values $x,x^*$ are independent with identical mean vector of length $R(\beta|u+v|)$. Thus
$$
  \mathbb E|x-x^*|^2=2\mathbb E[1-R(\beta|u+v|)^2],\qquad
               \beta\mathbb E|x-x^*|^2\longrightarrow3.           \tag{4}
$$
Indeed $|u+v|\to 2$ in probability. The probability it is below one is $O(\beta^{-2})$ by the fourth moments of $u-x$ and $v-x$ from §2. Above one the rescaled integrand is uniformly bounded with limit three in probability. Exchangeability and the triangle inequality through $u$ also give $\mathbb E|x-x^*|^4=O(\beta^{-2})$. The pair has simultaneous orthogonal symmetry in $\mathbb R^4$. Hence $\mathbb E(\psi(x)-\psi(x^*))^2=\mathbb E|x-x^*|^2$.

To handle clipping, let $\epsilon$ be the $C^1$ error in (2), $h=|x-x^*|$, and use stars for evaluations at $x^*$. There is an absolute $C$ for which
$$
 |F_+-F^*_+ - \mathbf1_{\{G>0\}}(G-G^*)|
       \le C h\big(\epsilon+\mathbf1_{\{|G|\le C(\epsilon+h)\}}\big).
$$
Off the event the signs agree at both points and the gradient error controls the difference, using arc length at most $\pi h/2$. On the event use the uniform Lipschitz bounds. Since $G$ has no atom at zero and $h\to0$ in probability, Cauchy–Schwarz and the fourth moment show that the mean squared error times $\beta$ vanishes. Interchanging $a,b$ changes the sign of $G$ and preserves $(G-G^*)^2$ under the comparison law. Independence of the anchor pair and (4) therefore give
$$
 \beta\,\mathbb E(F_+-F_+^*)^2
   =\tfrac12\,\mathbb E(\psi(a)-\psi(b))^2\,
                       \beta\,\mathbb E(\psi(x)-\psi(x^*))^2+o(1)
   \longrightarrow 3 .
$$
Return to the ordinary ring by the relative comparison. Combining with (3) proves
$$
     D\,\frac{d_{i,k}}{m_{i,k}}\longrightarrow\frac{3}{4\theta}
$$
uniformly on the indicated interval. There are $2(n-i_0)$ positions there. The earlier sum is nonnegative and at most $-\log m_{i_0,0}=O(\sqrt P+1)$ by the [logarithm telescope](WILSON_SHIFT_FLOW.md#3-paying-once-for-each-link) and (3). This proves the second limit of (1).

## 5. Checks and scope

~~~sh
python3 -B -W error scripts/check_wilson_shift_loops.py | diff -u data/wilson_shift_loops.json -
~~~

The numerical replay compares direct character quadrature with the modified Bessel ratios $I_{l+1}(\beta)/I_1(\beta)$ for eight positive labels at seven cutoffs. It also integrates (4) against the exact separation-angle density $(2/\pi)\sin^2t\,w(2\beta\cos(t/2))/w(\beta)^2$ for $u,v$. This density follows by integrating $x$ from $K_\beta(u,x)K_\beta(x,v)$. The replay checks the transfer and the second moment of the chord. The clipped-score asymptotic is the written argument in §4.

Two features are special to this example. The projected transfer is a product with a known first character, and one can remove the long arms with a relative density estimate. Both facts enter before the local rotation calculation. The four-dimensional Wilson field has growing spatial volume and interacting spatial plaquettes. Its bare coupling need not follow the time-only choice here. This computation gives no lower bound on its mass.
