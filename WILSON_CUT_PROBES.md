# Bounding an entire band with finitely many fixed cuts

[Signed energies](WILSON_SLAB_PERIODS.md) · [Cut dictionaries](WILSON_CUT_DICTIONARY.md) · [Finite records](WILSON_FINITE_WALL.md) · [Short-time test](WILSON_ASPECT_PRESSURE.md) · [Checks](scripts/wilson_cut_probes.py) · [Record](data/wilson_cut_probes.json)

A **single list of $M$ spatial configurations** can test every reading of a complete cut. The measurements are conditional means at the opposite cut. One can bound the undetected part explicitly in terms of $M$ and an ordinary partition ratio. A second use of the same construction bounds transfer eigenvalues from above and below. The cut configurations contain all the fine links. The existence result puts no bound on the cost of finding them or evaluating a bridge at those configurations.

## 1. Signal bound

Let $P$ be the symmetric positive Wilson transfer divided by its Perron eigenvalue on a finite periodic spatial lattice in all sectors. Use an even clock $t\ge4$. In product Haar write
$$
 K_t=P^t,\qquad D_t(x)=K_t(x,x),\qquad z_t=\operatorname{Tr}K_t,\qquad
 \pi_t(dx)=D_t(x)\,dx/z_t .
$$
The following data are invariant under common scalar normalization of the transfer,
$$
 G(x,y)=\frac{K_t(x,y)}{\sqrt{D_t(x)D_t(y)}},\quad
 R=\frac{z_t^2}{z_{2t}},\quad
 r(y)=\int G(x,y)^2\,\pi_t(dx)=\frac{D_{2t}(y)}{z_tD_t(y)} .
$$
Here $0<G\le1$ by positivity and the Gram inequality, and $1/R=\int r\,d\pi_t$. On the **time-$2t$** ring center a real reading $F$ in $\pi_{2t}$ and let $\nu_F$ be its measure of [signed differences of transfer energies](WILSON_SLAB_PERIODS.md#2-proof-at-arbitrary-coupling). The opposite conditional mean at $y$ is
$$
 f(y)=\mathbb E_{2t}[F(X_0)\mid X_t=y]
     =\int F(x) G(x,y)^2\,\pi_t(dx)/r(y).
$$
This formula specifies a version at each fixed $y$. The compact Wilson kernel gives strictly positive continuous diagonal densities.

For each integer $M\ge1$ there exist at most $M$ fixed configurations $y_i$, independent of $F$ and the threshold $\theta$, with the following property. Set
$$
 J_{ij}=G(y_i,y_j)^2,\quad b_i=r(y_i)f(y_i),\quad
 \epsilon_M=\frac2{M+2}.
$$
With $J^+$ the Moore–Penrose inverse, for every square-integrable $F$,
$$
 \boxed{\displaystyle
 \nu_F((-\infty,\theta])\le e^{t\theta}
 \left[R b^\top J^+b+\min\left\{
 R\epsilon_M\|F\|_{L^2(\pi_t)}^2,\quad
 \sqrt{R\epsilon_M}\|F\|_{L^4(\pi_{2t})}^2,\quad
 R\epsilon_M\|F\|_\infty^2\right\}\right].}                       \tag{1}
$$
Use $+\infty$ for an unavailable norm. In particular if the $M$ conditional means vanish and the standardized fourth moment on the original ring is at most $K$, the fraction of variance in this band is at most
$$
                   e^{t\theta}\sqrt{\frac{2 K R}{M+2}} .          \tag{2}
$$
This includes negative differences and transitions between excited states. A shorter-time norm in (1) can be large compared to variance on the longer ring. There is no uniform claim about this ratio for rare readings. For those the [adjacent-step record](WILSON_FINITE_WALL.md) supplies a different bound in the original variance.

At bounded $R$ and $t\theta$ the number of tests for a given accuracy in (2) stays bounded through refinement. The configurations can change with the mesh. If a reading with variance one carries weight $\delta$, then $R b^\top J^+ b$ must be at least $e^{-t\theta}\delta-\sqrt{2 K R/(M+2)}$. Thus one can test for the signal by checking a fixed span of functions of the original cut.

## 2. Choosing the configurations

Here is a selection proof for any real Hilbert space of unit features $v_x$ with probability law $\pi$ and covariance $A=\int v_x\otimes v_x\,d\pi$. Work in their separable closed span. The covariance is positive trace class of trace one. Write $Q$ for orthogonal projection off the selected features, initially the identity. Put $B=QAQ$. We can arrange
$$
                  \|B\|_{\rm op}\le 2/(M+2)                      \tag{3}
$$
after at most $M$ choices. If $B=0$ we stop.

At step $k$ with $s=k/2$ maintain $s\|B\|<1$ and
$$
                 \Psi_s(B)=\operatorname{Tr} B(I-sB)^{-1}\le1 .
$$
This holds at zero. The top eigenvalue alone gives $\|B\|\le1/(1+s)$. Set $p=s+1/2$ and $U=(I-pB)^{-1}$. Each summand in $\Psi_s$ grows by a factor at most two, so $\Psi_p\le2$. We also have
$$
   \Psi_p(B)-\Psi_s(B)
       =\tfrac12\operatorname{Tr} B^2 U(I-sB)^{-1}
       \le\tfrac12\operatorname{Tr} B^2 U^2 .                    \tag{4}
$$
For a proposed point let $w=Qv_x\ne0$, $e=w/\|w\|$, and compress $B$ to $e^\perp$, extending by zero on $e$, to obtain $B'$. The exact decrease in $\Psi_p$ is
$$
   \Psi_p(B)-\Psi_p(B')
       =\frac{\langle w,UBU w\rangle}{\langle w,U w\rangle}.      \tag{5}
$$
Indeed the inverse on $e^\perp$ extended by zero is $U-(Ue\otimes Ue)/\langle e,Ue\rangle$, by multiplication with the compressed $I-pB$. Add $e\otimes e$ for the full inverse of $I-pB'$. Take the trace of the difference divided by $p$ and use $U^2-U=pUBU$. Only differences from identity are traced in the infinite-dimensional case.

Weight (5) by $\langle w,Uw\rangle\,d\pi$. Since $\int w\otimes w\,d\pi=B$, its weighted mean is $\operatorname{Tr} B^2 U^2/\Psi_p(B)$, at least the right side of (4). A point with at least this mean exists. Select it, update $Q$ and $B$, and obtain $\Psi_p(B')\le1$. Compression also preserves $p\|B'\|<1$. The induction proves (3), with no dimension factor. This is an existence argument involving the true covariance.

## 3. From features to signed energies

Take the unit vectors $u_x=K_{t/2}(x,\cdot)/\sqrt{D_t(x)}$, so $\langle u_x,u_y\rangle=G(x,y)$. Use $v_x=u_x\otimes u_x$, with Gram kernel $G^2$ pointwise, and $\pi=\pi_t$. Write $S F=\int F(x)v_x\,d\pi_t$. Then $SS^*=A$ and for the projections in §2,
$$
    \|(I-Q)SF\|^2=b^\top J^+b,\qquad
    \|QSF\|^2\le\epsilon_M\|F\|_{L^2(\pi_t)}^2 .
$$
The first equality is orthogonal projection in a finite Gram matrix. On the time-$2t$ ring the joint density of opposite cuts is $K_t(x,y)^2/z_{2t}$. Consequently
$$
  \int e^{-tE}\,d\nu_F(E)
       =\mathbb E_{2t} F(X_0)F(X_t)=R\|SF\|^2 .                   \tag{6}
$$
In the transfer basis the weights are $\lambda_i^t\lambda_j^t/z_{2t}$ for eigenvalues of $P$. Null rows contribute zero to this moment. Truncation extends it from bounded to square-integrable readings by Cauchy–Schwarz and equivalence of the two finite-cutoff measures.

For the fourth-moment option put $D=\sqrt R\,QS$ acting on $L^2(\pi_{2t})$. Equation (6) gives $\|D\|_{2\to2}\le1$ by Cauchy–Schwarz on the two opposite cuts. Equation (3) gives $\|D\|_{\infty\to2}\le\sqrt{R\epsilon_M}$. For a Hilbert unit vector $g$, the adjoint has $\|D^*g\|_2\le1$ and $\|D^*g\|_1\le\sqrt{R\epsilon_M}$ under the same measure. Hölder gives $\|D^*g\|_{4/3}\le\|D^*g\|_1^{1/2}\|D^*g\|_2^{1/2}$. Duality bounds $\|DF\|^2$ by the middle term of (1). Apply $e^{-tE}\ge e^{-t\theta}$ on the band.

**A check for any chosen list.** For either Gram kernel $L=G^2$ here or $L=G$ below define $g_i(x)=L(x,y_i)$, $J_{ij}=L(y_i,y_j)$ and
$$
 \widehat L(x,y)=g(x)^\top J^+g(y),\qquad
 \epsilon_{\rm obs}^2=
  \iint |L(x,y)-\widehat L(x,y)|^2\,d\pi_t(x)d\pi_t(y).
$$
The difference is the Gram kernel of $Q v_x$. Its integral operator is $S^*QS$, whose norm is $\|QAQ\|$. Its Hilbert–Schmidt norm $\epsilon_{\rm obs}$ therefore works in place of $\epsilon_M$ even for a list chosen by some other method. For the selected lists, $\epsilon_{\rm obs}^2\le\epsilon_M$ by the unit trace bound. The residual integrand is bounded by one by Cauchy–Schwarz. The comparison requires a bound on the true integral, accounting for sampling error if estimated.

## 4. Direct eigenvalue bounds

Use the original features $v_x=u_x$ and select a list for $L=G$ by §2. Then $A=P^t/z_t$. The ordered eigenvalues $\mu_i$ of
$$
  (J^+)^{1/2}\left(\int g(x)g(x)^\top d\pi_t(x)\right)(J^+)^{1/2}
$$
with zeros appended are the eigenvalues of $\widehat L$ in $L^2(\pi_t)$. The full integral operator has the same nonzero eigenvalues as $A$. By positive ordering and the min-max principle, for $\epsilon=\epsilon_M$ on the selected list, or $\epsilon=\epsilon_{\rm obs}$ on an arbitrary list,
$$
 \mu_i\le \frac{\lambda_i^t}{z_t}\le\mu_i+\epsilon,\qquad
 \frac1{\mu_1+\epsilon}\le z_t\le\frac1{\mu_1},\qquad
 \frac{\mu_i}{\mu_1+\epsilon}\le \lambda_i^t
       \le\frac{\mu_i+\epsilon}{\mu_1}.                           \tag{7}
$$
Use a nonempty list so $\mu_1>0$. For instance $\mu_{k+1}+\epsilon<e^{-t\theta}\mu_1$ excludes every transfer energy at or below $\theta$ after the first $k$ levels. This compares individual energies above the vacuum. For a single pin the upper estimate on $z_t$ is just $1/r(y_1)$.

**A finite test for the vacuum correction.** If $z_t\le H$ with $H\ge1$, (7) gives a list of at most $\lceil4H\rceil$ cuts with $\mu_1\ge1/(2H)$. Conversely that lower bound on $\mu_1$ on any list gives $z_t\le2H$. For the [dyadic short-time condition](WILSON_ASPECT_PRESSURE.md#5-two-ways-to-apply-the-result) with $s_j/n_j\to j^{-2}$ a sufficient condition is a list of at most $\lceil4\exp(4j/9)\rceil$ cuts at $t=s_j$ with
$$
                      \mu_1\ge \tfrac12 \exp(-4j/9) .
$$
The additive $\log 2$ disappears after dividing the log by $j$. The number of cuts is independent of the refining mesh at each fixed index. There is no claim that the lists have been found for these physical Wilson laws. This converts the trace problem into a lower bound on one finite matrix eigenvalue whose entries require short-clock kernel integrals. All the propagation and field assumptions of the referenced tests still apply.

Run `python3 -B scripts/wilson_cut_probes.py` for the [finite controls](data/wilson_cut_probes.json). They cover 72 greedy updates, 168 comparisons on centered subspaces and 168 on subspaces annihilated by the selected probes. They use synthetic positive transfers and do not evaluate Wilson bridge kernels.

## 5. Why a variance bound alone can fail

Even with bounded $R$, finitely many opposite conditional means cannot give a nontrivial uniform bound on the **fraction** at signed energies $E\le\theta$ for all square-integrable readings of general positive transfers, however small the positive $\theta$. Here is a finite example. Fix $N\ge3$, an even $t$ and on $N+1$ points take
$$
    P_\delta\propto
       \operatorname{diag}(1,\lambda,\ldots,\lambda)
             +(\delta/N)\mathbf1\mathbf1^\top,\qquad
                    \lambda=N^{-1/t},\qquad\delta>0
$$
in Perron units. This has strictly positive entries and positive spectrum. As $\delta\downarrow0$ at fixed $N$, $z_t\to2$ and $z_{2t}\to1+1/N$.

For any list of at most $N-2$ pins pick two untested excited sites. Give them opposite readings of equal magnitude, zero elsewhere, and normalize to variance one in $\pi_{2t}$. Exchange symmetry makes the mean and all tested conditional means exactly zero. The standardized fourth moment tends to $N(N+1)/2$. At $\delta=0$ the multiplication operator is entirely within the $\lambda$ eigenspace, so all signed mass is at zero. For any fixed $\theta>0$ the fraction at $E\le\theta$ tends to one as $\delta\downarrow0$. Indeed the projection onto the whole excited cluster is continuous across this limit by separation from the top eigenvalue, and all differences within that cluster tend to zero. The conclusion is uniform over lists because the untested pairs are equivalent by symmetry.

The [record](data/wilson_cut_probes.json) checks the same contrast for $N=4,16,64$, $\delta=10^{-6}$, $t=4$ and $\theta=0.01$. It includes the extra available pin at the vacuum site, giving $N-1$ tested positions in those examples. These spectra have a positive gap above the vacuum. Their small signed differences come from the excited cluster. This explains why the two conclusions (1) and (7) must be kept distinct.
