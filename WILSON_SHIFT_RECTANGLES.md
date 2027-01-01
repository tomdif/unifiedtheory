# Which Wilson rectangles retain the signal of a moving cut?

31 December 2026 · Proof for review · [Signed scores](WILSON_SHIFT_FORCE.md) · [One spatial shift](WILSON_ONE_SHIFT.md) · [Checks](scripts/check_wilson_shift_rectangles.py) · [Record](data/wilson_shift_rectangles.json)

Two related results study larger changes to the field. The [whole-column estimate](WILSON_SHIFT_STIFFNESS.md) conditions on an exterior through all times. The [joint redraw estimate](WILSON_SHIFT_SWEEPS.md#4-independently-hiding-many-pairs-of-spatial-links) only retains the anchor and a subset of the pairs on two consecutive slices.

## 1. One rectangle of height two

Use the [four-dimensional ordinary Wilson cube and moving cut](WILSON_SHIFT_FORCE.md#1-a-test-using-ordinary-fields). In brief, the gauge group is $SU(2)$, $L=PD=2n\ge8$, the coefficient is $\beta$, there are $M=3L^3$ spatial links per slice, and a half-period spatial translation of one closing gives partition quotient $\chi$, deficit $\delta=1-\chi$ and rate $\mathcal I/P=-\log\delta/P$. Average uniformly over all $N=(n-1)M$ positions moving the first half forward from tick one, and over ordinary samples. Use any deterministic order within each tick. Write $\mathbb E_{\rm av}$ for that average.

At the current spatial edge and tick $i$, let $u$ be the old link and $a_h$ the spatial link at time $i+h$ transported back by the two actual time lines to the same frame. Then $a_1=w$ is the new link. Each
$$
                   T_h(u)=u\cdot a_h
$$
is the normalized trace of a width-one temporal Wilson rectangle of height $h$. Keep the forward path fixed when taking conditional means of the old link. The two laws $\pi_\pm$ are the incoming laws for the ordinary and half-translated anchor, each multiplied by the same crossing factor $e^{\beta u\cdot w}$ and normalized. Write $W=W_j$ and $W'=W_{j+1}$ for the signed differences divided by the sums of the two weights before and after this move, $v_j=\mathbb E_0W^2$ in the ordinary law, and
$$
 \begin{aligned}
   g&=\tfrac\beta2(1-W'^2)(\pi_+u-\pi_-u),&
   G&=\sqrt{\frac{DM}{\beta v_j}}\,|g|,\\
   R_h&=\sqrt{\frac{DM}{v_j}}\,|a_h\cdot g|
    =\tfrac12\sqrt{\frac{DM}{v_j}}(1-W'^2)
       |\pi_+(\beta T_h)-\pi_-(\beta T_h)| .
 \end{aligned}
$$
Only the two conditional expectations on the last line are required once the scores are known.

**Theorem.** For every $\beta\ge1$, with absolute constants $c,p>0$,
$$
 \Pr_0(R_2\ge cG\mid\text{all raw links except the upper edge at }i+2)
          \ge p.                                                    \tag{1}
$$
For each $h=1,2,3,4$ and any $\beta>0$, under the [one-shift extraction and reconstruction assumptions](WILSON_ONE_SHIFT.md#1-result-and-quantifiers),
$$
 \boxed{\displaystyle m_{\rm phys}\ \ge\
       \frac{2}{25 h^4}
       \left(\limsup_P\limsup_D \mathbb E_{\rm av}R_h\right)^2 .}    \tag{2}
$$
All rates take the mesh limit first. In particular, along refinements with $\beta\ge1$, the single height-two test captures any nonvanishing mean response $G$ up to an absolute factor. The height-one test has no such guarantee from this argument. Section 5 gives a model in which **all** functions of the height-one trace together lose the rate.

There is also a converse at the level of the shift rate. Four short rectangles at the same edge, measured jointly with sufficiently many polynomial moments, recover that rate by a sum of nonnegative losses, §4. No lower bound uniform in physical size has been proved for that sum on the four-dimensional trajectory.

## 2. A fresh direction from the future of the ordinary field

Given every other link, a single raw link on the original cube has conditional law proportional to $e^{t b\cdot x}$ against normalized area on $S^3$, $|b|=1$, $0\le t\le6\beta$. There are six incident faces. Transporting it by fixed group elements preserves this form.

For any unit vector $e$ the density of $z=e\cdot x$ on $|z|\le1/2$ is at most $C\sqrt{1+t}$, uniformly over the tilt direction. Indeed write $B=b\cdot e$, $A=\sqrt{1-B^2}$. Before normalization in $z$ this density is
$$
  \sqrt{1-z^2}\,e^{tBz}
   \frac{\sinh(t A\sqrt{1-z^2})}{t A\sqrt{1-z^2}}.
$$
Use the continuous value at zero. The integral is at least $c_0 e^t(1+t)^{-3/2}$ by rotating to the tilt axis and integrating where $1-b\cdot x$ lies between $1/(2+2t)$ and $1/(1+t)$. For $A\ge1/4$ the numerator including the quotient is at most $C_0 e^t/(1+t)$ by $Bz+A\sqrt{1-z^2}\le1$. For $A<1/4$ it is at most $e^{3t/4}$. This proves the density bound.

For $h\ge2$ the vector $g$ and both scores are fixed when the raw spatial edge at $i+h$ varies. In the stated range this edge lies strictly after $i+1$ and strictly before $L$. Thus for $g\ne0$,
$$
  \Pr_0\left(\sqrt\beta\,|a_h\cdot g|<b_0 |g|
         \mid\text{all other links}\right)\le C_1 b_0
               \qquad(\beta\ge1,\ 0<b_0\le1/2).
$$
Use $e=g/|g|$ and take a small fixed $b_0$ to prove (1). At $g=0$ the asserted event in (1) is automatic. The edge at height one is inside the incoming integral as a conditioning variable, which prevents the same argument.

For use below, the matrix $A_4$ with rows $a_1,\ldots,a_4$ has rank four almost surely. More precisely for every move and $\beta\ge1$,
$$
         \Pr_0(\sqrt\beta\,\sigma_{\min}(A_4)\le t)\le C_2 t
                    \qquad(0<t\le1/4).                             \tag{3}
$$
If the least singular value is at most $t/\sqrt\beta$, some unit linear combination of the rows has norm at most that size. At least one coefficient has absolute value at least $1/2$. The associated row has distance at most $2t/\sqrt\beta$ from the span of the other three. Pick a measurable unit normal to their span, condition on all raw links except the selected row's spatial link, and then sum the bounds for the four choices. Here the sign score does not enter, so the height-one row is allowed too. For any fixed $\beta>0$ the same absolute continuity also gives rank four. The four rectangles share temporal links. Conditioning on those time links is harmless.

## 3. Uniform price and a bound on the rate

Use the [mixed closing and intermediate field](WILSON_SHIFT_FORCE.md#2-passing-from-a-random-closing-to-the-ordinary-measure) of the signed argument. Write $\mathbb E$ for that expectation, $\sigma,\tau$ for its signs, $p_0=1+\rho$, $\rho=\delta/(2-\delta)$, and
$$
  \pi=\tfrac12(1+W')\pi_++\tfrac12(1-W')\pi_-,
  \qquad \Delta_j=\pi[(W-W')^2],\qquad d_j=\mathbb E\Delta_j .
$$
The field after dropping $u$ and before dropping its temporal frame contains all the $a_h$. The law of $u$ in that field is $\pi$. The covariance identity gives
$$
 F_h=\beta |u-a_h|^2,\qquad K_h=\pi(F_h^2),\qquad
             4(a_h\cdot g)^2\le\Delta_j K_h
$$
because $\pi[(W-W')F_h]=-2a_h\cdot g$. In particular $\Delta_j$ itself depends only on the anchor and one-step cut.

For the price use $a_0=u$ and $B_k=\beta |a_{k-1}-a_k|^2$, a single temporal plaquette. The chord triangle inequality gives $F_h\le h\sum_{k=1}^h B_k$. The [one-face estimate](WILSON_SHIFT_FORCE.md#4-the-cost-of-the-temporal-plaquette) bounds both laws' second moments of $B_k$ by $25$ and their fourth moments by an absolute constant. Hence $\mathbb E_0 F_h^2\le25h^4$ and $\mathbb E F_h^4\le C h^8$.

Some rectangles extend past the midpoint. Only the first two equalities of the sign comparison (5) in the signed argument are needed for these. Both $K_h$ and $F_h^2$ are invariant under relabeling the anchor. Condition $\sigma$ on the post-move and pre-move fields respectively, leaving $\tau$ in place. This gives
$$
 p_0(\mathbb E_0 K_h-\mathbb E_0 F_h^2)
       =\mathbb E[(W'-W)\tau F_h^2],\qquad
 \mathbb E_{\rm av}K_h\le25h^4+C h^4/\sqrt N .
$$
For the final estimate use Cauchy–Schwarz and $\sum d_j\le1$. In contrast, the full comparison (7) in the signed argument is applied only to $\Delta_j$, which does not use the later slices. It follows that
$$
 4(\mathbb E_{\rm av}R_h)^2
     \le \mathbb E_{\rm av}K_h\,
         \frac{DM}{N}\sum_{j<N}\frac{\mathbb E_0\Delta_j}{v_j}
     \le (25h^4+O(h^4/\sqrt N))\frac{DM}{N}(-\log\rho+4).
$$
Now $N/(PDM)=1/2-1/(PD)$ and $-\log\rho=\mathcal I+\log(1+\chi)$. This proves (2).

## 4. A hierarchy of nonnegative tests using the four scalar traces

At each fixed post-move field let $f_{j,d}$ be the squared norm of the $L^2(\pi)$ projection of $W-W'$ onto polynomials of total degree at most $d$ in $(T_1,T_2,T_3,T_4)$. Equivalently take the supremum of
$$
   \frac{(1-W'^2)^2}{4}
          \frac{|\pi_+ q-\pi_- q|^2}{\operatorname{Var}_\pi q}       \tag{4}
$$
over those polynomials $q$ with positive variance, taking zero for an empty test. This follows by centering $q$ and using the signed conditional measure formula. In addition to the score only joint trace moments through $2d$ enter (4). The coefficients of the optimizing polynomial may depend on the post-move field. Almost surely $A_4$ is invertible, so the space coincides with **all** polynomials in $u$ to the same degree. In particular $f_{j,d}$ is independent of the later frames as a function of the one-step cut. At degree one its value is
$$
      f_{j,1}=\beta^{-2} g^\top(\operatorname{Cov}_{\pi}u)^{-1}g .
$$
The covariance is positive definite since $\pi$ has strictly positive density on the sphere. In (4) the polynomial basis itself can be redundant. Use the variational formula or a covariance pseudoinverse in that basis.

Write $s_j=\mathbb E_0 W_j$ and
$$
 b_{j,d}=\mathbb E_0\frac{f_{j,d}}{1+W'},\qquad
    \delta_d=s_0\prod_{j<N}\left(1-\frac{b_{j,d}}{s_j}\right).
$$
By [the exact overlap calculation](WILSON_SHIFT_FORCE.md#6-exact-loss-from-the-overlap-of-two-one-link-laws),
$$
       0\le b_{j,d}\le \mathbb E_0\frac{\Delta_j}{1+W'}
            =s_j-s_{j+1},\qquad s_N=\delta>0 .                     \tag{5}
$$
Thus every factor is positive and at most one. Each degree supplies a lower bound on the shift rate by $-\log\delta_d/P$, increasing with degree. Crucially the denominators here are the actual signed means $s_j$.

For an explicit degree, set
$$
 r=\frac1{48(1+\beta)},\qquad
 d_*=\left\lceil \frac2r\left(12\log L+4\log(8/r)+\log 2\right)
                                                        \right\rceil .
$$
Then
$$
 \boxed{\displaystyle
  \delta\le\delta_{d_*}\le\delta+\tfrac32 L^{-20},\qquad
  \limsup_P\limsup_D\frac{-\log\delta_{d_*}}P
       =\limsup_P\limsup_D\frac{\mathcal I}P .}                    \tag{6}
$$
In particular $d_*=O((\log L)^2)$ for $\beta=O(\log L)$. This does not require a hypothesis on how much energy lies in low angular modes.

### Uniform polynomial approximation of the old score

As in [the mixture argument](WILSON_SHIFT_FORCE.md#7-recovering-the-deficit-from-finitely-many-conditional-moments), the two weights as functions of $u$, each including the common outgoing factor, are positive mixtures of $e^{\beta h\cdot u}$, $|h|\le6$. Extend them to $u\in\mathbb C^4$. For $|\operatorname{Im}u_k|\le2r$ every phase angle has magnitude at most $24\beta r\le1/2$. The real part of the denominator of $W$ is therefore at least $\cos(1/2)$ times the sum of the absolute integrands. The quotient is analytic and bounded by $2$ throughout this tube, independently of the relative sizes of the two mixtures.

Substitute $u_k=\cos\theta_k$. For $|\operatorname{Im}\theta_k|\le r$ each imaginary part of $u$ is at most $\sinh r\le2r$. Shifting the four Fourier contours bounds the coefficient at $m\in\mathbb Z^4$ by $2e^{-r|m|_1}$. The tail beyond $|m|_1=d_*$ is at most
$$
       2 e^{-rd_*/2}\left(\sum_{\ell\in\mathbb Z}e^{-r|\ell|/2}\right)^4
                   \le 2 e^{-rd_*/2}(8/r)^4\le L^{-12}.
$$
Evenness in each angle makes the truncated series a real polynomial of total degree at most $d_*$ in the four cosines. This approximates $W$ on the entire real unit cube and hence on $S^3$. Subtracting $W'$ costs no degree. Therefore $0\le\Delta_j-f_{j,d_*}\le L^{-24}$ pointwise outside a null set.

### No division by a rare sign probability

Let $E_j=\Delta_j-f_{j,d_*}$. It is even under anchor relabeling since the polynomial space is unchanged and the score changes sign. At the post-move field the conditional chance of $\sigma=+$ is $(1+W')/2$. Hence
$$
  \mathbb E_0\frac{E_j}{1+W'}
   =\frac4{p_0}\mathbb E\left[\frac{1_{\sigma=+,\,\tau=+} E_j}{1+W'}\right]
   =\frac2{p_0}\mathbb E[1_{\tau=+} E_j]
   =\frac1{p_0}\mathbb E E_j\le L^{-24}.
$$
The last equality flips both signs and relabels the anchor. Thus the error in (5) is small even if $W'$ gets very close to $-1$.

Start the product defining $\delta_{d_*}$ at $s_0$. At each step the running excess over the exact $s_j$ is multiplied by a number in $[0,1]$ and increased by at most $L^{-24}$. Since $N<3L^4/2$, this proves the first assertion of (6). For fixed $P$ the lower limits in $D$ of the two deficits agree. Apply the decreasing extended negative logarithm to obtain the ordered rate. This argument does not give a relative error along arbitrary joint diagonals.

The result concerns a finite list of **conditional** moments at each cut, with the signed scores retained. The [separate likelihood recursion](WILSON_SHIFT_FORCE.md#7-recovering-the-deficit-from-finitely-many-conditional-moments) also permits computing the scores from conditional data with uniform absolute error. Formula (6) uses exact scores. Estimating raw moments with noisy data and inverting a covariance of high-degree polynomials is a separate numerical question.

### Fewer moments if nonlinear processing is permitted

The same four traces permit a second lower bound at degree $k-1$ with $k=\lceil64(1+\beta+\log L)\rceil$. Invert their linear map at the fixed post-move field. Use [the density projection (21)](WILSON_SHIFT_FORCE.md#7-recovering-the-deficit-from-finitely-many-conditional-moments) to get two positive densities $\widetilde p_\pm$ within relative error $\epsilon=L^{-32}$ of $p_\pm$. Evaluate their overlap $\widetilde H$ by (15) of that note, keeping $\lambda=(1+W')/2$ exact. The integrand $xy/(\lambda x+(1-\lambda)y)$ is increasing in each argument and homogeneous of degree one. Consequently
$$
 (1-\epsilon)H_j\le\widetilde H\le(1+\epsilon)H_j,\qquad
 f=(1-W'^2)\left(1-\frac{\widetilde H}{1-\epsilon}\right)_+
                \le\Delta_j .
$$
The lost amount is at most $2\epsilon(1-W'^2)/(1-\epsilon)$. After division by $1+W'$ this is at most $4\epsilon/(1-\epsilon)$. Using $f$ in the same product instead of $f_{j,d_*}$ bounds the excess over $\delta$ by $4N\epsilon/(1-\epsilon)$, again with no sign restriction or lower bound on $\delta$. This uses a nonlinear function of the conditional moments. The projection in (4) has the additional property that individual polynomial tests give lower bounds by themselves.

### Where the required loss has to occur

Under the hypotheses of [the growing-lag recognition estimate (1)](WILSON_SHIFT_DROP_WINDOW.md#1-results-for-the-interacting-cube), put $j_a=(a-1)M$. Pointwise $(1-R)/(1+R)\ge 2(1-R)_+^2-1$ for $R\ge0$. Consequently $s_{j_a}\ge2m^{\rm cut}_a-1$, and
$$
 0\le-\log s_0+\sum_{j<j_a}-\log(1-b_{j,d}/s_j)
     \le -\log s_{j_a}\le C'\exp[-c'(L/\lceil a^\nu\rceil)^3]
$$
when the right side of the recognition estimate is sufficiently small. The same bound holds for the nonlinear lower test. For $\beta\asymp\log D$ take $a=\lfloor\beta^\gamma\rfloor$ for any fixed $0<\gamma<1/20$ with $1<\nu<1/(20\gamma)$. The angular losses after this lag alone therefore give the rate in (6), and the initialization $-\log s_0$ can be dropped. This interval still shrinks to zero in physical length.

## 5. A test with a known answer and refining spatial circles

A calculation in two dimensions separates the two kinds of scalar information. Take two independent two-dimensional periodic $SU(2)$ Wilson lattices, each a spatial circle of $S$ edges and time period $L=PD=2n$. Exchange them by $H$. Take $S/D\to b>0$ and $\beta=\theta D^2$, $\theta>0$. There are $M=2S$ edges per time slice. Both the spatial and temporal spacings now vanish. This extends the [one-site loop control](WILSON_SHIFT_LOOPS.md), with a different scaling of $\beta$.

Define $f_{\rm tr}$ at each move to be the squared norm of projection of $W-W'$ onto **all** functions of $T_1=u\cdot w$ in $L^2(\pi)$. Let $f_{\rm lin}=f_{j,1}$ from §4. For any such family $f$ let
$$
  J(f)=\frac1P\sum_{j<N}\frac{\mathbb E_0[f/(1+W')]}{s_j}.
$$
Then along the joint limit $D,P\to\infty$,
$$
 \boxed{\displaystyle
    \frac{\mathcal I}P\longrightarrow E=\frac{3b}{2\theta},
    \qquad J(f_{\rm lin})\longrightarrow E,\qquad
                     J(f_{\rm tr})\longrightarrow0 .}              \tag{7}
$$
The degree-one result holds also with a single test at each cut, the trace of the winding spatial loop through the old edge in the mixed slice. This trace is linear in that edge with the other entries fixed. The height-one result allows arbitrary nonlinear tests of the temporal plaquette trace and optimization separately at **every** post-move field.

The [ordered plaquette calculation](WILSON_SHIFT_RAYS.md#2-exact-propagation-on-two-wilson-cylinders) obtains the full limiting gap in this control using the angle of a deterministically updated reading.

### Convolution in area

Write $K_\beta(u,w)=e^{\beta u\cdot w}/\int e^{\beta u\cdot z}dz$. On a circle, fixing a spanning tree by vertex gauge changes leaves the conjugacy class of the product of the links. The characters $\psi_\ell$ of this product form an orthonormal basis of gauge-invariant functions. Integrating one edge against $K_\beta$ replaces it by its new value in a character and multiplies that character by $r_\ell=I_{\ell+1}(\beta)/I_1(\beta)$. This follows from central convolution, since each edge enters once in the product. Hence a whole time step has multipliers $r_\ell^S$, and a partly advanced arm of $i$ ticks and $k$ edges has multipliers $r_\ell^{iS+k}$. The latter statement also follows by integrating the moved edges one at a time in the old frame. The remaining arm acts similarly on the outgoing side. The use of mixed slices requires no gauge fixing of a shared temporal link.

Use $r_1=q$, $\psi_1(x)=\psi(x)=2\Re x$. The [one-cylinder spectral calculation](WILSON_SHIFT_LOOPS.md#2-spectrum-and-the-spacing-limit) gives $0<r_\ell\le q^\ell$ for $\ell\ge1$, $\beta(1-q)\to3/2$ and
$$
     -DS\log r_\ell\longrightarrow b\ell(\ell+2)/(2\theta).
$$
Thus $E$ is the actual lowest positive energy. With $Z=\sum_\ell r_\ell^{LS}$ the exchange deficit is $1-\sum_\ell r_\ell^{2LS}/Z^2=2q^{LS}+O(q^{2LS})$. This proves the first limit of (7).

### Projection onto the first spatial character

Restrict temporarily to $\lceil D\sqrt P\rceil\le i\le n-\lceil D\sqrt P\rceil$ and put $\alpha=q^{iS}$. On both circles $q^k=1+o(1)$ uniformly for $0\le k\le S$ since $-S\log q=O(1/D)$. Let $A,B$ be the two anchor holonomies and $X,Y$ the two mixed holonomies. Call the moving circle the first one. Uniformly on this interval,
$$
        W/\alpha=\tfrac12(\psi(A)-\psi(B))(\psi(X)-\psi(Y))
                        +o_{C^1(u)}(1).                            \tag{8}
$$
Indeed each incoming series is $1+q^{iS+k}\psi(A)\psi(X)+O_{C^1(u)}(\alpha^2)$ with the appropriate arguments. The character norm is at most $\ell+1$ and the derivative norm at most $\ell(\ell+1)$ by the sum of phases for $\psi_\ell$. Multiplying by other links is isometric, so there is no factor $S$ in this estimate. Divide the difference of the products by their sum. The outgoing arms are also $1+o(1)$ uniformly since their areas are at least $(L-i-1)S$.

For the mixed closing the joint law of the anchors, common cut entries, $w$ and $u$ is therefore $1+o(1)$ **relatively** against independent Haar entries with $u$ drawn from $K_\beta(w,\cdot)$ given $w$. This follows by integrating the incoming and outgoing arms except the displayed crossing. The same relative estimate holds for $\pi$ against $K_\beta(w,\cdot)$ uniformly in the retained data. Haar holonomies have $\mathbb E\psi=0$, $\mathbb E\psi^2=1$, so $\xi_j/\alpha^2\to1$. Also $\rho/\alpha^2\to0$ since $n-i\ge D\sqrt P$ up to rounding.

For the reference conditional law the mean vector of $u$ is $qw$. A function with spherical Lipschitz constant $\epsilon$ has variance $O(\epsilon^2/\beta)$ there and under the relative perturbation, by comparison with its value at $w$ and $\mathbb E |u-w|^2=2(1-q)$. Thus the centered error in (8) has conditional squared norm $o(1/\beta)$ uniformly. The main term in (8) is affine in $u$. Averaging its conditional variance under the reference law gives
$$
 \frac14\,\mathbb E(\psi(A)-\psi(B))^2
            \left(1-q^2\right)=\frac{1-q^2}{2}.
$$
Here $\psi(X)$ is twice a unit linear form in $u$, with variance one under Haar and conditional mean the same form at $w$ times $q$. Uniform relative comparison transfers conditional variances by minimizing over constants. Combining these facts,
$$
       \mathbb E f_{\rm lin}
           =\alpha^2\left(\tfrac12(1-q^2)+o(1/\beta)\right),
       \qquad \mathbb E(\Delta_j-f_{\rm lin})=o(\alpha^2/\beta).
$$
The same proof uses only the centered winding character at that edge. The sign comparison in §4 gives $\mathbb E_0[f_{\rm lin}/(1+W')]=\mathbb E f_{\rm lin}/p_0$, and $p_0s_j=\xi_j+\rho$. Each central move thus contributes $(3/2+o(1))/\beta$ before division by $P$. There are $(1+o(1))PDS$ such moves. This saturates the entire available upper bound $\mathcal I/P$ in (5), so all omitted moves together contribute $o(1)$ even for the full $\Delta_j$.

### Why every test of the single temporal trace misses this rate

Under the reference conditional law, given $t=u\cdot w$ one has $u=tw+\sqrt{1-t^2}\,v$ with $v$ uniform on the transverse two-sphere. The true conditional density relative to this angular law is $1+o(1)$ uniformly, because the relative comparison holds before and after conditioning on $t$. Consequently
$$
            \mathbb E_\pi[u\mid t]=tw+o(1)\sqrt{1-t^2}.
$$
The squared norm of this conditional mean after centering is $O(\beta^{-2})+o(1/\beta)$ in expectation over $t$. Indeed $\pi[(1-t)^2]=O(\beta^{-2})$ and $\pi[1-t^2]=O(1/\beta)$ by the single-link moment bounds. The leading term in (8) has bounded linear coefficient. The centered error already has squared norm $o(1/\beta)$, so contraction of orthogonal projection gives $f_{\rm tr}=o(\alpha^2/\beta)$ on the central interval. The omitted moves were bounded above by the full remaining budget. This proves (7).

The same limits hold if each normalized loss $x$ in $J$ is replaced by $-\log(1-x)$. On central moves the full $x=O(1/\beta)$ by the preceding estimates, and the unused logarithmic budget is already $o(P)$ before division by $P$. This separation concerns the two-cylinder law. It gives no exclusion of a scalar plaquette signal in four dimensions.

### Exactly how much of the rate each extra height detects

Let $f_{[h]}$ use the linear span of the first $h$ centered rectangle traces, and $f_{\{2\}}$ just the single centered height-two trace. Then
$$
 \boxed{\displaystyle
   J(f_{[h]})\ \longrightarrow\ \frac{h-1}{3} E
       \quad(1\le h\le4),\qquad
   J(f_{\{2\}})\ \longrightarrow\
      \frac b{2\theta}\,\mathbb E\frac{Z}{Z+3/2},
       \quad Z\sim\chi^2_3 .}                                      \tag{9}
$$
Here $\chi^2_3$ denotes the sum of the squares of three independent standard normal variables.

To justify the reference experiment for several heights, keep three extra full steps after tick $i+1$ in the central interval. The remaining long arm is still $1+o(1)$ uniformly by its area. In the common temporal frame of these consecutive steps every ordinary link transition is $K_\beta$ with normalization one. Integrating unused links leaves $w$ Haar and $a_2,a_3,a_4$ a chain from $w$ with transition $K_\beta$, independent of the other hybrid entries in the reference experiment. The true joint law is within $1+o(1)$ relatively. In (8) write the main term as $c\cdot u+c_0$, where $c_0$ is independent of $u$. The vector $c$ is independent of this forward chain and of $w$ under the reference experiment. Indeed another edge in the moving circle supplies a Haar factor in the product other than $u$, since $S\ge2$ eventually. The factor $\psi(A)-\psi(B)$ has second moment two, giving $\mathbb E[cc^\top]=I_4/2$.

Let $\Sigma$ be the covariance under $K_\beta(w,\cdot)$. Its eigenvalue along $w$ is $v_\parallel\sim3/(2\beta^2)$, and each orthogonal eigenvalue is $v_\perp\sim1/\beta$. Indeed $\beta(1-t)$ converges with all fixed moments to a Gamma variable of shape $3/2$ and rate one by the [one-link density](WILSON_SHIFT_LOOPS.md#2-spectrum-and-the-spacing-limit). The two eigenvalues are $\operatorname{Var}(t)$ and $\mathbb E(1-t^2)/3$. For a linear subspace $V$ of allowed coefficients the averaged projection of $c\cdot u$ has squared norm
$$
           \tfrac12\operatorname{Tr}(\Sigma P_{\Sigma^{1/2}V})
$$
conditional on the chain, by the covariance inner product and the second moment of $c$. Here $P$ with a subscript denotes Euclidean orthogonal projection. Passing from the actual law to this formula incurs $o(1/\beta)$ error for the scaled score in (8), **uniformly even when the directions are almost dependent**. For a linear target the projected energy is its variance minus the minimum residual variance over the subspace. Both variances compare multiplicatively by the relative density estimate, and both are $O(1/\beta)$. The centered error in (8) has norm $o(1/\sqrt\beta)$, so its effect is also $o(1/\beta)$ by contraction.

For $V=\operatorname{span}(a_1,\ldots,a_h)$ the dimension is $h$ almost surely and the span contains $w$. The result per move in scaled units is $(v_\parallel+(h-1)v_\perp)/2+o(1/\beta)$. For $V=\operatorname{span}(a_2)$ the leading expression is
$$
          \frac12\,\frac{a_2^\top\Sigma^2 a_2}{a_2^\top\Sigma a_2}.
$$
Now $\beta(1-(w\cdot a_2)^2)$ converges in law to $Z$ by the same Gamma limit. Multiplying the quotient by $\beta$ gives the limit $Z/(Z+3/2)$ in distribution, and the scaled quotient is bounded by $\beta\|\Sigma\|$. Use the same sign comparison and number of central moves as in (7). The outer moves cost $o(1)$ after division by $P$. This proves (9).

For $b=\theta=1$ the four limiting reference energies are $0,0.5,1,1.5$ and the single height-two value is approximately $0.287816$. The numerical replay integrates these leading covariance expressions at finite $\beta$. It does not replace the two long arms by exact finite-period data.

## 6. Scope of verification

~~~sh
python3 -B -W error scripts/check_wilson_shift_rectangles.py | diff -u data/wilson_shift_rectangles.json -
~~~

The replay tests conditional projections in finite laws, uniform approximation constants and the area and angular formulas behind the two-cylinder limits. The proof of (7) also uses the uniform long-arm estimates in §5. No numerical test simulates the four-dimensional continuum limit. The open question in (6) is a lower bound on the log loss per physical length for the interacting theory. The moment lists themselves retain conditioning on the entire moving cut.
