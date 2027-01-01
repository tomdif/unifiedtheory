# Restoring a Wilson transfer through the first spatial cycle

1 January 2027 · Analytic proof for review · [Repeated rows](WILSON_CYLINDER_ROW.md) · [One-link estimates](WILSON_FACE_LAPLACE_ORDER.md) · [Earlier upper interval](WILSON_SEAM_FLUCTUATIONS.md)

**Result.** There is a different positive semidefinite interpolation between the original Wilson three-cylinder test and a rank-one row. At an intermediate coefficient $g=b-y$ retain the terms in which the omitted part of the normalized one-link convolution is used on a forest. At the full end $y=0$ it takes at least four such insertions to make a change. On the actual isotropic law, the resulting change of log curvature is at most
$$
                         C(q+1)L^3(y/b)^4
$$
for sufficiently small $y/b$, uniformly in volume by §5. Thus one can omit $0\le y\le o(b L^{-3/4})$ at fixed physical period. No pressure, susceptibility, phase, diagonal transfer or continuum assumption enters this finite estimate. The interpolation changes the test on the interior of the interval. In particular this does not estimate the response of an ordinary row with **all** temporal coefficients set to $b-y$.

## 1. Clocks and row operators

Use the four-dimensional periodic $SU(2)$ Wilson model, all electric sectors, probability Haar and price $p_f=1-\operatorname{Re}U_f$ with the real quaternion component equal to the half trace. Use the single coefficient $b>0$ of a measurement pair. The three spatial sides are $L=PD$ ticks, where $4\mid P$ and $D$ is the mesh denominator. Put $S=L^3$. Take a positive integer offset $d$ such that $s=2dD$ divides $L$, and $q=L/s\ge2$. Write $Z(t)$ for the ordinary partition function at $t$ time ticks. Set
$$
  \mathscr D_d=\log Z(qs)-2\log Z((q+1)s)+\log Z((q+2)s),
  \qquad V_d=1-e^{-\mathscr D_d}.
$$
For $d=1$ the physical lengths are $P,P+2,P+4$ and $q=P/2$. For $d=P/4$ they are $P,3P/2,2P$ and $q=2$. Both satisfy $0\le V_1\le\mathscr D_d$ by convexity of the ordinary log power sum and the [offset comparison](WILSON_CYLINDER_ROW.md#1-two-choices-of-clocks).

Let $E$ be the $3S$ edges of the nearest-neighbor spatial torus. Each edge is listed once with a positive orientation. Connectivity and cycles below use the undirected graph. It is simple, bipartite and of degree six. On one link use convolution $C_t$ with kernel $e^{-t(1-x\cdot x')}$, and write $w(t)$ for its integral. Put
$$
 B_y=\frac{w(b)}{w(b-y)}C_{b-y},\qquad H_y=C_b-B_y\qquad(0\le y\le b).
$$
Both operators are positive semidefinite by [normalized convolution order](WILSON_CYLINDER_ROW.md#3-a-uniform-oscillation-bound-at-all-coefficients). In detail, the multipliers for $C_t/w(t)$ on the spherical harmonics of degree $l$ are $r_l(t)=I_{l+1}(t)/I_1(t)$ in modified Bessel notation, nondecreasing because each consecutive ratio is the mean of $x$ against a tilt $e^{tx}(1-x^2)^{n-1/2}$ on $[-1,1]$. At zero the normalized kernel is the projection onto constants. Also $w(b-y)/w(b)\le(1-y/b)^{-3/2}$ for $y<b$ from monotonicity of $t^{3/2}w(t)$.

On the Hilbert space of spatial links let $\Pi$ be the projection averaging vertex gauges and $a$ multiplication by the exponential of $-b/2$ times the sum of spatial prices. Write
$$
 \begin{split}
 T&=a\Pi\Big(\bigotimes_{e\in E} C_b\Big)\Pi a,\\
 R_y&=a\Pi\Big(
       \sum_{\substack{F\subset E\\ F\ {\rm forest}}}
          \bigotimes_{e\in E} [\,H_y\ \text{if }e\in F,\ 
                                      B_y\ \text{otherwise}\,]\Big)\Pi a,\\
 U_y&=T^{(s-1)/2}R_y T^{(s-1)/2},\qquad
 Z_j(y)=\operatorname{Tr} U_y^{\,j},\qquad j=q,q+1,q+2 .
 \end{split}                                                     \tag{1}
$$
Here $T$ is the ordinary temporal step by integration of the temporal gauges, exactly as in [the row identity](WILSON_CYLINDER_ROW.md#2-positivity-and-the-trace-identity). The ordinary kernel is strictly positive. The kernel of $H_y$ is generally signed. The sums in (1) are operator sums and do not require positivity of that kernel. All products are on a finite torus, all row kernels are bounded continuous and the traces in (1) exist by Hilbert–Schmidt class and $j\ge2$. Cyclicity combines the two fractional powers into integer gaps of $s-1$ ordinary steps.

In the unrestricted expansion the sum over $F$ gives $T$. Every term is positive semidefinite, so $0\preceq R_y\preceq T$. We have $R_0=T$. At $y=b$ the $B_b$ link is constant and $H_b$ integrates to zero. Every nonempty forest has a leaf. Integration of its vertex gauge annihilates that term, since no other incident link depends on the gauge. Thus
$$
              R_b=w(b)^{3S}(a\otimes a)
$$
in rank-one notation, where $a$ in this display denotes the spatial half-weight as a vector.

On simultaneous link harmonics $\boldsymbol l=(l_e)_{e\in E}$ the sum inside $R_y$ equals the unmodified tensor multiplier times
$$
             \mathfrak f_y(\boldsymbol l)
              =\Pr\{\text{the selected edges form a forest}\},
 \qquad
       \Pr(e\ \text{selected})=1-\frac{r_{l_e}(b-y)}{r_{l_e}(b)},       \tag{2}
$$
independently over edges. This is a real probability in the harmonic representation. As $y$ increases the event becomes less likely by monotone coupling. Consequently $R_y$ and $U_y$ decrease in positive semidefinite order, even after the compression and the two spatial half-weights. The rank-one endpoint stays nonzero after sandwiching by $T^{(s-1)/2}$ since $\langle a,T^{s-1}a\rangle>0$. All $Z_j(y)$ are positive. In particular
$$
  \Delta_y=\log Z_q(y)-2\log Z_{q+1}(y)+\log Z_{q+2}(y)
      \ \ge 0,\qquad \Delta_0=\mathscr D_d,\quad \Delta_b=0 .
$$
Nonnegativity uses Cauchy–Schwarz on eigenvalues. This keeps the cancellation of any factor $A B^j$ common to the three traces.

## 2. A local bound for the loss of a single cycle

For a simple spatial cycle $C\subset E$ let $J_C$ be the row obtained by using $H_y$ on $C$ and $C_b$ everywhere else inside the same compression as $T$. Missing terms in the expansion of $R_y$ have at least one simple cycle, so
$$
                         0\preceq T-R_y\preceq\sum_C J_C .          \tag{3}
$$
Indeed the right side counts every missing positive semidefinite summand at least once, by expanding the other factors. For every $t\ge2$ and $0\le y/b=\delta\le1/4$,
$$
   0\le\frac{\operatorname{Tr}J_C T^{t-1}}{\operatorname{Tr}T^t}
                     \le (12\delta)^{|C|}.                         \tag{4}
$$
The lower bound follows from positive semidefiniteness. The ratio is exactly the expectation, in the ordinary isotropic Wilson law of length $t$, of the product over $e\in C$ of
$$
         h_y(p_e)=1-\frac{w(b)}{w(b-y)}e^{y p_e}
$$
on one temporal row. Indeed the link kernels are central, so integrating one gauge projection supplies precisely the time connectors even for the signed insertions. Put $X_e=bp_e$. The bounds above imply $0\le 1-w(b)/w(b-y)\le3\delta/2$, hence
$$
 |h_y(p_e)|\le\tfrac32\delta+\delta X_e e^{\delta X_e}
                      \le 4\delta e^{X_e/2}.
$$
For the last estimate use $\sup_{x\ge0} x e^{-x/4}=4/\mathrm e$. Moreover
$$
 \mathbb E_{t,b}\exp\left(\tfrac12\sum_{e\in C}X_e\right)
   \le \left(\frac{w(b/2)}{w(b)}\right)^{|C|}
   \le 2^{3|C|/2}.
$$
This is the common-direction [face Laplace estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound). Here it follows directly by replacing $C_b$ on the cycle by $C_{b/2}\preceq (w(b/2)/w(b))C_b$ in that one row and tracing against $T^{t-1}$. Multiplication gives (4). No independence of plaquette prices is used.

There are at most $6S\,5^{k-1}$ simple cycles of length $k$, by starting at a vertex and using nonbacktracking paths. The minimum length is four. For $0\le\delta<1/60$, summing (3)–(4) gives
$$
  0\le\frac{\operatorname{Tr}(T-R_y)T^{t-1}}{\operatorname{Tr}T^t}
       \le A(\delta),\qquad
        A(\delta)=\frac{6S}{5}\frac{(60\delta)^4}{1-60\delta}.        \tag{5}
$$

## 3. Repeating the row without changing the reference law

For positive Hilbert–Schmidt operators $0\preceq U\preceq V$ and $j\ge2$ integer,
$$
 0\le \operatorname{Tr}V^j-\operatorname{Tr}U^j
            \le j\operatorname{Tr}(V-U)V^{j-1}.
$$
Use min-max for the lower estimate. For the upper estimate take an eigenbasis of $V$ and apply the spectral Jensen inequality $\langle i,U^j i\rangle\ge\langle i,U i\rangle^j$ followed by the scalar tangent inequality at the corresponding eigenvalue of $V$. The series are absolutely convergent by the order and trace bounds. With $V=T^s$, $U=U_y$, cyclicity and (5) at $t=js$ now give
$$
       0\le1-\frac{Z_j(y)}{Z_j(0)}\le j A(\delta).                    \tag{6}
$$
This argument always pays for a single modified row in an **ordinary** ring. It does not telescope through systems of several interacting modified rows.

If $(q+2)A(\delta)\le1/2$, put $D_j=\log Z_j(0)-\log Z_j(y)$. We have $0\le D_j\le 2jA(\delta)$. In $D_q-2D_{q+1}+D_{q+2}$ each sign costs at most $4(q+1)A(\delta)$, giving
$$
         \boxed{\left|\mathscr D_d-\Delta_y\right|
                                  \le 4(q+1)A(\delta).}           \tag{7}
$$
On a refining family take for example $y_*=b L^{-3/4}/\log(2+L)$. The error tends to zero for each fixed period, for **every** positive $b$ including a logarithmically growing coefficient. The direct bound by the number of faces times an individual price would require $y=o(b/L^3)$ at fixed period. The [earlier fluctuation calculation](WILSON_SEAM_FLUCTUATIONS.md) uses different steps and additional pressure and concentration hypotheses.

## 4. The interior quantity

A nonnegative one-row rate for the new path is
$$
         m_j(y)=-\frac1j\frac{d}{dy}\log Z_j(y)
              =\frac{\operatorname{Tr}(-U'_y) U_y^{j-1}}{Z_j(y)}.
$$
The kernels are differentiable in Hilbert–Schmidt norm by compact integration on a finite box with $w(b-y)>0$. The sign follows from (2). In particular, for $d=1$ and $y_*$ as above,
$$
 \boxed{\displaystyle
 V_1\le\mathscr D_1=
      \int_{y_*}^b
        [q\,m_q(y)-2(q+1)m_{q+1}(y)+(q+2)m_{q+2}(y)]\,dy
              +o_{D\to\infty}(1).}                                \tag{8}
$$
Here $P$ is held fixed through refinement before it is increased. This follows by integrating $-\Delta_y'$ to the exact zero at $b$ and applying (7). With $y_*=0$ it is exact, without the error. Small initial signed cost also holds in absolute value inside the integral by integrating the three nonnegative rates separately using (6).

One can describe $-R'_y$ by pivotal edges using (2). For each harmonic list and each $e$ delete $e$ and draw the other edges with their indicated probabilities. Multiply the probability that they form a forest and connect the endpoints of $e$ by $r'_{l_e}(b-y)/r_{l_e}(b)$, and sum over $e$. This is $-\partial_y\mathfrak f_y$, by multilinearity in the probabilities. Multiply by the unmodified tensor multiplier and apply the same compression. The pivotal event requires another path between the endpoints. This remains a statement about harmonic multipliers even where the link kernel is signed.

The required control of the signed combination in (8) over the remaining interval is open. In particular sign control on individual rates does not bound their three-clock contrast at a physical exponential rate. This estimate does not establish a mass gap.

## 5. A logarithmic bound even when the expected number of cycles is large

One can remove the smallness condition on $(q+2)A$ at the cost of different constants. This gives an estimate of the log loss per spatial site through a **fixed relative interval**. Put $\eta=\delta/(1-\delta)$. Then for $60\eta<1$,
$$
            0\le D_j\le j A(\eta),\qquad
          |\mathscr D_d-\Delta_y|\le 2(q+1)A(\eta).                \tag{9}
$$
In particular the loss per site is uniformly fourth order at the endpoint. At fixed nonzero $\delta$ this still has a volume factor in the total loss.

To prove it, let $J_{\boldsymbol l}$ denote the single-row operator obtained from $T$ by restricting the tensor convolution to one simultaneous list of link harmonic degrees. Use the probability
$$
       \nu_j(\boldsymbol l)=
             \frac{\operatorname{Tr}J_{\boldsymbol l}T^{js-1}}
                  {\operatorname{Tr}T^{js}}
$$
on these lists. All terms are nonnegative and sum to one by orthogonal expansion and monotone convergence in the trace. By (2) its average of $\mathfrak f_y$ equals $\operatorname{Tr} U_y(T^s)^{j-1}/Z_j(0)$. Trace Hölder and scalar Jensen give
$$
           \frac{D_j}{j}\le-\log\mathbb E_{\nu_j}\mathfrak f_y
                               \le \mathbb E_{\nu_j}[-\log\mathfrak f_y].
$$
At fixed list put $p_e^*=1-r_{l_e}(b-y)/r_{l_e}(b)$. The events of missing at least one edge of each cycle are decreasing in independent bits, so their intersection has probability at least the product. This positive association follows by induction, conditioning on the last bit and using the two-point covariance inequality for decreasing functions. Hence
$$
 -\log\mathfrak f_y\le \sum_C-\log(1-\prod_{e\in C}p_e^*)
       \le \sum_C\prod_{e\in C}[-\log(1-p_e^*)].
$$
Indeed in the logarithmic series one may bound all but one of the factors $(p_e^*)^k$ by $p_e^*$ and use $p_e^*\le-\log(1-p_e^*)$.

For $\lambda_l=l(l+2)$, the eigenvalue of the negative unit-sphere Laplacian, the modified Bessel equation gives
$$
       (t I_1(t)^2 r_l'(t))'=\lambda_l I_1(t)^2 r_l(t)/t.
$$
The term in parentheses vanishes at zero, as is seen from the series for the two Bessel functions. Since $I_1'/I_1=1/t+r_1(t)$ and $1-r_1(t)\le 3/(2t)$, we have $I_1'/I_1\ge\max(1/t,1-1/(2t))\ge 2/3$. Thus for $0<u<t$, $I_1(u)^2/I_1(t)^2\le(u/t)e^{-2(t-u)/3}$, using the two lower bounds $1/t$ and $2/3$ separately. Integrate the differential equation and use $r_l(u)\le r_l(t)$ to obtain
$$
         \frac{r_l'(t)}{r_l(t)}\le \frac{3\lambda_l}{2t^2},
       \qquad -\log(1-p_e^*)\le\frac{3\eta\lambda_{l_e}}{2b}.
$$

Finally for any set $C$ of distinct edges,
$$
               \mathbb E_{\nu_j}\prod_{e\in C}\frac{\lambda_{l_e}}b
                             \le 8^{|C|}.
$$
In the trace defining the expectation replace those one-link kernels $C_b$ by $(-\Delta_{S^3}/b) C_b$. These are positive semidefinite convolutions by their multipliers and smooth at fixed $b$. The kernel divided by the original one is $3x-b(1-x^2)$ with $x=1-p_e$, by the spherical Laplacian applied to $e^{b x}$. Its absolute value is at most $3+2X_e\le5e^{X_e/4}$. The ordinary one-row Laplace comparison of §2 at strength $1/4$ gives the claimed estimate since $5(4/3)^{3/2}<8$. Thus each cycle in the bound on $D_j/j$ costs at most $(12\eta)^{|C|}$. Summing exactly as in (5) gives (9). This bound needs no expansion of a logarithm of a signed configuration weight.
