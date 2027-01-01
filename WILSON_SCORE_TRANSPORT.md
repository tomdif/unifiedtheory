# Removing time-dependent components of the Wilson score and transporting the clock

[Three-clock inequality](WILSON_THREE_CLOCK_SCORE.md) · [Local link changes](WILSON_LOCAL_SUPPRESSION.md#6-a-variational-subtraction-by-local-link-changes) · [Finite checks](scripts/wilson_score_transport.py) · [Fixed window](WILSON_RESPONSE_WINDOW.md) · [Record](data/wilson_score_transport.json)

There are two distinct reductions of the high-coupling score integral.

* Ordinary plaquette correlations at the opposite step and its first two neighbors give a **strict subtraction for every positive Wilson coupling**. Additional time translates allow a projection onto nearly equal transfer energies.
* A trial rate of change of the clock can cancel a diagonal energy drift. The comparison below uses integer time periods only. It keeps the physical threshold of the [three-clock test](WILSON_THREE_CLOCK_SCORE.md#3-a-sufficient-physical-bound-using-fixed-shapes), at the cost of measuring the residual on a moving set of periods.

The size of the surviving covariance on the refining trajectory remains open. Strict subtraction at fixed mesh supplies no fixed improvement factor as the mesh tends to zero.

## 1. A strict Wilson subtraction

Use the ordinary periodic $SU(2)$ spatial box with each side at least four. Let $K=K_\beta$ denote the symmetric gauge-projected Wilson transfer and $Z_t=\operatorname{Tr}K^t$. Write $M_i$ for the temporal real plaquette sum on step $i$ plus half the spatial sums at its ends. On even clocks $t\ge8$ set
$$
 C_t(r)=\operatorname{Cov}_{t,\beta}(M_0,M_{t/2+r}),\qquad
 \mu_t=\partial_\beta\log Z_t/t .
$$
A common scalar normalization of $K$ can be used throughout. It shifts all $\mu_t$ equally. For $|r|\le t/2-2$, in an orthonormal eigenbasis on the invariant space,
$$
 C_t(r)=\sum_{i,j} a_{ij}\cosh(r y_{ij}),\qquad
 a_{ij}=\frac{(\lambda_i\lambda_j)^{t/2-1}}{Z_t}
    |(K'-\mu_t K)_{ij}|^2,\quad y_{ij}=\log(\lambda_i/\lambda_j).
$$
Indeed insert the two centered steps into the cyclic trace, and average the two orders. Both intervening powers are positive integers so zero eigenvalues can be omitted. Only the equal-energy terms can pair with any function of $K$ in the Hilbert–Schmidt argument of [§2 of the three-clock proof](WILSON_THREE_CLOCK_SCORE.md#2-proof-at-finite-cutoff).

Suppress $t$ in $C_t$. One can replace $C(0)$ in that proof by
$$
 \boxed{\quad C^*=C(0)-
   \frac{2(C(1)-C(0))^2}{C(2)-4C(1)+3C(0)} .\quad}             \tag{1}
$$
Take zero subtraction for a zero denominator. This is the minimum over $u\in\mathbb R$ of $\sum a_{ij}[1-u(\cosh y_{ij}-1)]^2$, using $2(\cosh y-1)^2=\cosh(2y)-4\cosh y+3$. In particular the equal-energy contribution is preserved and the bound is nonnegative.

**Why the subtraction is strictly positive.** Normalize the one-link temporal convolution to be Markov. On invariant functions $K=wTw$, where $T$ is the product of the normalized convolutions, $V$ is the spatial real plaquette sum and $w=e^{\beta V/2}$ is multiplication. Indeed integrating temporal connectors gives the gauge projection, which acts as identity here. For $\beta>0$, $T$ has strictly positive quadratic form on nonzero functions. Expand its kernel proportional to $\exp(\beta x\cdot y)$ on the product of unit quaternion spheres. Each term contributes a sum of squares of polynomial moments with positive coefficients. Polynomials are dense by Stone–Weierstrass. Thus $K$ is injective on the invariant space.

We have $T1=1$, $TV=\tau V$ with $\tau=r_\beta^4$ and $r_\beta$ the mean first coordinate under the one-link tilt $e^{\beta x_1}$. Each face has four distinct links and the mean of each shifted quaternion is $r_\beta$ times its center. Also $r_0=0$ and $r_\beta'$ is a variance. With $U=w^2$, differentiation gives
$$
 w^{-1}[K,K']w^{-1}=TUT'-T'UT+\tfrac12[TUT,V].
$$
Here $V$ in the commutator is multiplication. Its matrix element between the constant and the function $V$ is
$$
 \langle 1,w^{-1}[K,K']w^{-1}V\rangle
  =\tau'\int U V+\tfrac12\int U\,[T(V^2)-\tau^2 V^2]>0.        \tag{2}
$$
The first term is nonnegative by $\int V=0$ and monotonicity in $\beta$. The second is strictly positive by the strictly positive convolution density and nonconstant $V$. Consequently some entry of $K'$ joins distinct positive eigenvalues, which gives $C(1)>C(0)$ and a positive denominator in (1). This strictness concerns the original Wilson score. An independently chosen change of variables could already have removed some entries.

## 2. A projection using additional time translates

For any real polynomial $P$ of degree at most $d$ with $P(1)=1$, $2d\le t/2-2$, one may instead use
$$
 C^P=\sum_{i,j} a_{ij}P(\cosh y_{ij})^2 .
$$
Expanding the square in $\cosh(r y)$ uses only $C(r)$ for $0\le r\le2d$. Equivalently one may take the infimum $C^{\rm opt}$ over such polynomials. It is measurable by using rational coefficients in powers of $z-1$. The proof applies also after a diagonal score correction as below.

Here is a limiting interpretation, conditional on an earlier-time moment bound. Symmetrize the measures $\nu_t=t^2\sum a_{ij}\delta_{t y_{ij}}$ by reflection. If $t\to\infty$, $t^2 C_t(\lfloor at\rfloor)$ stays bounded for some $0<a<1/2$ and $\nu_t\Rightarrow\nu$, then
$$
                 \limsup t^2 C^{\rm opt}\le \nu(\{0\}).          \tag{3}
$$
In fact the hypothesis gives a uniform exponential moment at $a/2$. For every even polynomial $R(x)=S(x^2)$ with $R(0)=1$, use $P_t(z)=S(2t^2(z-1))$. At $z=\cosh(x/t)$ this tends locally uniformly to $R(x)$. The squared integrands are uniformly integrable because $2t^2(\cosh(x/t)-1)\le x^2e^{|x|/t}$ and the degree is fixed. The upper limit is therefore at most $\int R^2 d\nu$. Polynomials are dense in $L^2(\nu+\delta_0)$ since a function orthogonal to all of them defines a finite signed measure whose Laplace transform is analytic near the imaginary axis with all derivatives zero at the origin. Fourier uniqueness gives zero. Approximate the indicator of zero, symmetrize and normalize by the values at zero, which tend to one. This proves (3). Frequencies tending to zero on this scale can contribute to the atom. No absence of such an atom or uniform coupling integral follows from this observation alone.

## 3. A diagonal correction read at integer clocks

On the same fixed spatial box let $q\ge8$ be even and write
$$
 F_t=\log Z_t,\qquad D_q=2F_q+F_{4q}-3F_{2q},\qquad
 A=K^8\frac{Z_{2q}}{Z_{2q+8}},\qquad
 m_t=\frac{Z_{t+8}Z_{2q}}{Z_t Z_{2q+8}}.
$$
The thermal mean of $A$ at clock $t$ is $m_t$, in particular $m_{2q}=1$. For a nonnegative trial rate $\omega$ use the same insertion $K'+(\omega/8)KA$ for the three clocks $t=q,2q,4q$. Its mean per step is $\mu_t+(\omega/8)m_t$. Its centered reflected squared norm, after any subtraction from §1 or §2, is
$$
 \boxed{\quad
 \Psi_t=C_t^*+
  \frac{\omega}{4}m_t(\mu_{t+8}-\mu_t)
  +\frac{\omega^2}{64}\left[
       \frac{Z_{t+16}}{Z_t}\left(\frac{Z_{2q}}{Z_{2q+8}}\right)^2-m_t^2
                        \right]\ge0 .\quad}                     \tag{4}
$$
This follows by expanding the squared norm. The diagonal correction has no effect on the terms removed by the polynomials. In (4) one may also use $C_t(0)$, $C_t^P$ or $C_t^{\rm opt}$ for $C_t^*$. The new terms are clock ratios and ordinary plaquette means.

For an algebraic example take two positive eigenvalues $1,z$ with $0<z<1$, allowing the eigenvectors to rotate. There is only one nonzero absolute energy difference, so (1) removes its whole contribution. At a fixed $q$ write $c=Z_{2q}/Z_{2q+8}$. If $z'/z=\omega c(1-z^8)/8$, the corrected diagonal scores are $\omega c/8$ and $z'/z+\omega c z^8/8$. They agree, giving $\Psi_t=0$ at all three clocks even when the original diagonal score variance was positive. This demonstrates the subtraction at one $q$. The moving-clock application requires estimates throughout its window.

Put
$$
 G_q^2=2(\sqrt{\Psi_q}+\sqrt{\Psi_{2q}})^2+
        16(\sqrt{\Psi_{2q}}+\sqrt{\Psi_{4q}})^2 .
$$
As in the [Hilbert–Schmidt comparison](WILSON_THREE_CLOCK_SCORE.md#2-proof-at-finite-cutoff), pair with the powers at the other two clocks. The same correction is used at each clock, so its mean at the intermediate clock cancels. This gives
$$
 D_q'+\frac{\omega q}{8}(2m_q-6m_{2q}+4m_{4q})
       \le qG_q\sqrt{e^{D_q}-1}.
$$
The prime differentiates the unmodified deficit. No derivative of a trial correction is taken.

For $t=kq$ with $k=1,2,4$, the log increment $F_{t+2k}-F_t$ equals
$\log\mathbb E_t A^{k/4}+(k/4)\log(Z_{2q+8}/Z_{2q})$. The second terms cancel. At the endpoints use $\log\mathbb E_t A^{k/4}\le(k/4)(m_t-1)$ by concavity. At the middle clock the first term is exactly $-L_q/2$, where $L_q=F_{2q}+F_{2q+8}-2F_{2q+4}$. Hence
$$
 D_q'+\frac{\omega q}{2}(D_{q+2}-D_q)
  \le qG_q\sqrt{e^{D_q}-1}+\tfrac34\omega q L_q .              \tag{5}
$$

**The middle error.** Let $Y=\log\lambda-\mathbb E_{2q}\log\lambda$ under the thermal probabilities proportional to $\lambda^{2q}$, omitting zero eigenvalues. Write $M(x)=\mathbb E_{2q} e^{xY}$. Then $M(x)\ge1$ and $M(-q)^2 M(2q)=e^{D_q}$. For $Y\ge0$ the nonnegative Taylor terms give
$$
 e^{8Y}-1-8Y\le (16/q^2)(e^{2qY}-1-2qY).
$$
For $Y<0$ the left side is at most $32Y^2\le(64/q^2)(e^{-qY}-1+qY)$. Adding the two nonnegative upper bounds and averaging gives
$$
 L_q\le M(8)-1\le (64/q^2)(e^{D_q}-1).
$$
Thus with $f_q=\min\{\pi/2,2\arccos e^{-D_q/2}\}$,
$$
 f_q'+\tfrac12\omega q(f_{q+2}-f_q)\le qG_q+48\omega/q .       \tag{6}
$$
Here $\sqrt{e^{D_q}-1}\le1$ on the active part and the coefficient $48$ is $(3/4)\cdot64$. For a rigorous chain rule first apply the same capped concave function to $D_q+\epsilon$. On the active part its derivative in the argument is $1/\sqrt{e^{D_q+\epsilon}-1}$ and $\sqrt{e^{D_q}-1}\le1$. At saturation the forward difference is nonpositive and the derivative vanishes almost everywhere. Use the regularized inequality in the following integration and take $\epsilon$ down to zero.

## 4. Transport to a deterministic final clock

Take an integrable trial $\omega(\beta)\ge0$ on $[\beta_0,b]$ and define
$$
 t(\beta)=n\exp\!\left(-\int_\beta^b \omega(r)dr\right),\qquad
 t_0=t(\beta_0),\qquad \epsilon_0=t_0^{-1/4}.
$$
Assume $t_0\to\infty$ on refinement, and $\max f_q(\beta_0)\to0$ over the initial window $|q/t_0-1|\le6\epsilon_0$. Starting at $\beta_0=0$ gives the latter exactly. Alternatively the [low-coupling trace estimate](WILSON_LOCAL_SUPPRESSION.md#5-suppression-on-the-initial-coupling-interval) under the stated Route C inputs allows $\beta_0=0.819$ if $t_0/\log n\to\infty$ on fixed spatial shapes. For the moving window use
$$
 J=\int_{\beta_0}^b
        \max_{q\ \mathrm{even},\ |q/t(\beta)-1|\le6\epsilon_0} qG_q(\beta)
           \,d\beta .                                           \tag{7}
$$
We claim $f_n(b)\le J+o(1)$ for each fixed shape. The spatial lattice stays fixed while the clock moves.

Start a pure birth chain $Q$ at one of the two even integers nearest $(1\pm 2\epsilon_0)t_0$. At state $q$ jump to $q+2$ at rate $\omega q/2$ in coupling time. Kill the chain on leaving the window of (7). Give killed paths value zero. The forward equation applied to (6) bounds the expected terminal value on survival by the initial value plus $J$ and an error at most $96/Q_0$. Indeed if a jump kills, the forward difference only decreases. Loss through a moving boundary discards nonnegative values. There are only finitely many states in the window and the boundaries are nondecreasing. For the error use the unrestricted chain, on which
$$
 \partial_\beta\mathbb E(1/Q)=-\omega\mathbb E[1/(Q+2)]
                         \le-\tfrac12\omega\mathbb E(1/Q).
$$

In process time $u=\int_{\beta_0}^\beta\omega$, $Q/2$ is the standard linear birth process, jumping by one at rate equal to its size. It is nonexplosive, for instance by stopping at level $N$ and bounding the stopped first moment by its initial value times $e^u$. The martingale $e^{-u}Q/Q_0$ has variance $2(1-e^{-u})/Q_0$, from the generator on $Q,Q^2$ or by summing $Q_0/2$ independent geometric populations of mean $e^u$. The geometric probabilities $e^{-u}(1-e^{-u})^{k-1}$ solve the one-ancestor forward equations. The maximal inequality thus gives probability $1-O(1/(t_0\epsilon_0^2))$ of staying within $\epsilon_0/2$ of one at all times. On this event the chain survives and its endpoint lies on its designated side of $n$ for large $t_0$. Thus there exist terminal clocks $q_-\le n\le q_+$, each within $6\epsilon_0 n$ of $n$, with $f_{q_\pm}(b)\le J+o(1)$ when $J$ stays bounded.

To interpolate, take convex weights on these two clocks with mean $n$. The averaged endpoint terms $2F_q+F_{4q}$ dominate $2F_n+F_{4n}$. Subtract a supporting line at $2n$ from $F$. The resulting values at $n,4n$ are nonnegative $e_1,e_4$ with $2e_1+e_4=D_n$. At each $2q_\pm$ the resulting value is at most $6\epsilon_0 D_n$ by the two chords to $n,4n$. Consequently
$$
 (1-18\epsilon_0)D_n\le\max(D_{q_-},D_{q_+}).
$$
On subsequences where $J$ stays below the cap by a fixed positive margin, invert the angle to obtain the claim. On subsequences where $J$ approaches or exceeds the cap it holds directly.

**A weighted alternative.** Let $p_\sigma(\beta,q)$ be the probability of $Q=q$ in the unrestricted process with initial sign $\sigma=\pm$, set to zero outside the window of (7). These deterministic weights are explicit. For $k=Q_0/2$, $l=q/2\ge k$, the unrestricted probability is
$$
 {l-1\choose k-1}e^{-ku}(1-e^{-u})^{l-k}
$$
by convolution of the geometric laws. Since killing only reduces the weights on the window, everything above holds with the smaller
$$
 J_{\rm av}=\max_{\sigma=\pm}
    \int_{\beta_0}^b \sum_q p_\sigma(\beta,q)\,q G_q(\beta)\,d\beta .    \tag{8}
$$

## 5. Physical interpretation and limits

Under the physical hypotheses of the [three-clock test](WILSON_THREE_CLOCK_SCORE.md#3-a-sufficient-physical-bound-using-fixed-shapes), one may use $I_X=J_X/\sqrt{v_X}$ in its (3) or (4). In particular
$$
            \limsup_j j\,\mathcal U\max_X J_X^2/v_X<1/66
$$
suffices. Indeed in the small-angle regime the cap is inactive, and $D_n\le (1+o(1))J^2/4$ in the same ordered upper-limit sense. A different trial rate is allowed on each spatial triple, including zero. With zero rate, one may simply use the original three clocks and (1), without a window or shifted ratios.

**A necessary concentration at zero frequency.** The projection in §2 also applies after integrating the coupling. Here is one precise conditional statement. At each finite mesh and on each shape choose a positive probability density $g(\beta)$ on the coupling interval. For $t=kq$ let $\widehat\nu_{q,k}$ be the measure at frequencies $t y_{ij}$ with weights from §1 for the centered insertion of §3 **before** polynomial subtraction. The weights are $a_{ij}$ with the insertion replaced, without the $t^2$ in §2. At $\beta=0$ omit zero eigenvalues. For each sign form the finite positive measure, assuming finiteness,
$$
 \mathcal N_\sigma=\int_{\beta_0}^b
     \sum_q\frac{p_\sigma(\beta,q)q^2}{g(\beta)}
     \sum_{k=1,2,4}\widehat\nu_{q,k}\,d\beta .
$$
Suppose that at each fixed physical index on a common extraction these measures have a uniform exponential moment at some positive rate and converge weakly to $N_\sigma$. These are **extra hypotheses**. For example the moment condition follows from boundedness with the same weights of the shifted corrected covariances at $r=\lfloor at\rfloor$ for one $0<a<1/2$, by the cosh expansion. The shift adds exactly the last two terms of (4) to $C_t(r)$.

With optimal polynomial subtraction,
$$
 \limsup J_{\rm av}^2\le36\max_\sigma N_\sigma(\{0\}).            \tag{9}
$$
Indeed Cauchy–Schwarz in (8) with weights $g p_\sigma$ and $\sum_q p_\sigma\le1$ leaves the squared integrand with weights $p_\sigma/g$. Use $G_q^2\le36\sum_k\Psi_{kq}$. For any fixed even polynomial $R$ with $R(0)=1$, use the approximants $P_t$ in §2 at each of these times. The errors in replacing their squares by $R^2$ tend to zero after integration by the same uniform tail estimate, since the minimum time in the window tends to infinity. Now approximate the indicator of zero as in (3), separately for each sign. This proves (9). It also allows restriction to a convergent subsequence for each of the finitely many shapes.

In particular, if positive energies accumulate at zero on that extraction under the field hypotheses, the limiting measures for the ten shapes must satisfy
$$
 \limsup_j j\max_{X,\sigma} N_{X,\sigma}(\{0\})/v_X\ge1/2376 .
$$
This follows from $36\cdot66=2376$. A continuous part of the limiting frequency measure, however large at a fixed index, cannot supply this signal under the moment hypothesis. This conclusion does not exclude an atom formed by different levels with vanishing scaled splittings.

This result separates off-diagonal variation of transfer eigenvectors from the component of the diagonal score predicted by a clock change. The trial rate must be paid for by following the shorter clocks earlier in the coupling integral. There is no estimate here that bounds the measured residual throughout weak coupling. The [finite checks](scripts/wilson_score_transport.py) include 108 strict subtractions and 12 exact three-clock drift cancellations in two-state controls, as well as 22,752 convex interpolation checks. They do not sample the four-dimensional Wilson law.
