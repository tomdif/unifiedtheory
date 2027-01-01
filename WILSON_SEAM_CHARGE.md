# Topological charge in the two-seam transfer test

24 December 2026 AST · Proof for review · [Route D Wave 45](mass_gap_swarm_20261221/route_d_rg_bridge/WAVE45_TOPOLOGICAL_71_AND_ECOVER_GIRTH6.md) · [Scalar argument](WILSON_SCALAR_FLOW.md) · [Interval replay](scripts/wilson_seam_charge.py) · [Results](data/wilson_seam_charge.json) · [Lean deductions](UnifiedTheory/Audit/WilsonSeamCharge.lean)

## 1. What can be proved

Wave 45 proposes that very slow topological relaxation can coexist with an effective spectral estimate for the observable used to test the physical transfer. We prove its Skellam information bound, improve it quantitatively, and give an explicit transfer criterion that permits such modes. Three distinctions matter.

* The finite Wilson differentiation and time translation identities hold for fixed observables, with the stated symmetry for the latter. The aspect $2L\times(4L)^3$ does **not** have symmetry exchanging time and space. Equating the temporal response to half the total requires another estimate.
* The seam score at the homogeneous endpoint does not control its integral. Section 3 gives a positive transfer with a rank-one open step and **zero endpoint charge score** for which the integrated charge speed is greater than $1.57$.
* Functions of a chosen charge need not contain all slow eigenfunctions, or form an invariant subspace. Section 4 gives a test for the discrepancy that does not differentiate the charge, even if it is discrete.

The result in §2 holds for every positive Skellam parameter. Sections 3–5 give **sufficient conditions** for the Wilson application. No weak-coupling Wilson charge law, spectral hypothesis or continuum mass gap is assumed proved.

## 2. A strict information bound without a parameter grid

Let $X,Y$ be independent Poisson variables of mean $t=\mu/2>0$ and $N=X-Y$. Write $p_\mu(n)=\Pr(N=n)$ and $\mathcal I(\mu)=\sum_n(\partial_\mu p_\mu(n))^2/p_\mu(n)$. Then
$$
 \boxed{\quad
 \frac1{2+1/\mu}\ \le\ \mu^2\mathcal I(\mu)\
 \le\frac1{2+1/\mu-1/(1+\mu/2+\mu^2/4)}\ <\ \frac12 .
 \quad}                                                                       \tag{1}
$$
For example at $\mu=100$ the upper bound is $0.497609485$. Both bounds tend to $1/2$ at infinity. The interval between them is $O(\mu^{-2})$ there.

The score for $\log\mu$ is
$$
       U(N)=\mu\,\partial_\mu\log p_\mu(N)=\mathbb E[X+Y-2t\mid N] .
$$
This follows by differentiating the absolutely convergent series for the probabilities. It is centered, even and square integrable. Also $\mathbb E N^2=\mu$, $\operatorname{Var}(N^2)=2\mu^2+\mu$, and $\mathbb E[U(N)N^2]=\mu$ by the moment generating function $\exp\{\mu(\cosh x-1)\}$ and differentiation. Cauchy–Schwarz gives the lower bound.

For the upper bound take an even test $f(N)$ and let $\Delta_\pm f(n)=f(n\pm1)-f(n)$. Put $c_{ij}=\mathbb E\Delta_+^i\Delta_-^j f(N)$, $d=c_{10}=c_{01}$, $c=c_{20}=c_{02}$. Define the first three Charlier polynomials by
$$
              C_0=1,\quad C_1(x)=x-t,\quad
              C_2(x)=x(x-1)-2tx+t^2 .
$$
They are orthogonal in the Poisson law with $\mathbb E C_i^2=i!t^i$. Shifting the summation variable gives
$$
 \mathbb E[f(N) C_i(X)C_j(Y)]=t^{i+j}c_{ij}\qquad(0\le i,j\le2).
$$
These finite identities also follow from the general [Poisson difference expansion of Last and Penrose](https://arxiv.org/abs/0909.3205). Directly, $\mathbb E[(X)_k f(X-Y)]=t^k\mathbb E f(N+k)$ for the falling factorial, and likewise for $Y$. The products remain integrable for $L^2$ tests by Cauchy–Schwarz and finite Poisson moments. In particular $\mathbb E[Uf]=2td$.

Since $\Delta_+\Delta_-=-\Delta_+-\Delta_-$,
$$
       c_{11}=-2d,\qquad c_{21}=c_{12}=2d-c,\qquad c_{22}=-2(2d-c).
$$
Bessel's inequality on just the eight nonconstant products gives
$$
 \begin{aligned}
 \operatorname{Var}f(N)
 &\ge 2t d^2+4t^2d^2+t^2\big[c^2+(t+t^2)(2d-c)^2\big]\\
 &\ge \left(2+\frac1{2t}-\frac1{1+t+t^2}\right)(2td)^2 .
 \end{aligned}
$$
The second line minimizes a scalar quadratic in $c$. Taking $f=U$ proves the upper bound since $\mathbb E U^2>0$. Finally $1+t+t^2-2t=(t-1/2)^2+3/4>0$. This proves (1) without extrapolating from any finite sample of $\mu$.

## 3. What the endpoint can and cannot say

Use the [two-seam geometry](WILSON_SCALAR_FLOW.md#4-only-the-symmetric-sum-of-two-seam-energies) and write $H=H_0+H_1$ for the sum of the two **unscaled** seam readings, including $b$. In the log density the seam term is $sH$. Write $X_s=H-\mathbb E_sH$. Take any fixed measurable charge $Q$ and let $\Pi_s$ be conditional expectation given $Q$, acting on centered functions. For a finite or countable charge law $p_s$,
$$
 \partial_s\log p_s(q)=\mathbb E_s[X_s\mid Q=q],\qquad
       \|\Pi_s X_s\|_2^2=\sum_{p_s(q)>0}\frac{p_s'(q)^2}{p_s(q)}
                         =4\|\partial_s\sqrt{p_s}\|_2^2 .                    \tag{2}
$$
All finite Wilson seam readings are bounded, so the derivatives pass under the integral, square-root differentiation holds in $\ell^2$, and the support is fixed. More generally use the charge law at zero as reference measure for densities. A definition of $Q$ changing with $s$ would require additional terms.

At $s=1$ and for time-translation invariant $Q$, let $H_{\rm time}$ be the sum over all temporal plaquettes including $b$, and $H_{\rm tot}$ the sum over all plaquettes. Then
$$
 \mathbb E_1[X_1\mid Q]=\frac1L\left(\mathbb E_1[H_{\rm time}\mid Q]-\mathbb E_1 H_{\rm time}\right)
              =\frac1L\,\partial_{\log b_t}\log p_{b_t,b_x}(Q)\big|_{b_t=b_x=b}
$$
where $b_t,b_x$ vary the temporal and spatial coefficients separately. The isotropic derivative gives the centered projection of $H_{\rm tot}$ if $Q$ is also fixed in $b$. These facts prove the identities in Wave 45 (1.4) with these qualifications. To obtain its (1.5) one needs the temporal derivative. Under an exact differentiable Skellam model the general upper bound is
$$
             \|\Pi_1 X_1\|^2
           \le \frac{(\partial_{\log b_t}\log\mu)^2}{2 L^2}.
$$
A temporal log derivative of magnitude $2\kappa b$, $\kappa=3\pi^2/11$, gives $18\pi^4 b^2/(121L^2)$. A leading scaling law for $\mu$ alone does not give an inequality with that exact constant. The derivative of the whole law also matters. The distribution of a bounded integer charge at fixed cutoff cannot literally have all the tails of a positive-parameter Skellam law. The approximation estimate in §4 allows for this.

### An endpoint counterexample with positive transfer

Fix $k>0$, $p=(1+e^{k/2})^{-1}$ and $a=k(1-p)$. Consider a two-state chain with the one-step matrix
$$
 T_s=\begin{pmatrix}e^{as}&1-p+p e^{ks}\\1-p+p e^{ks}&e^{as}\end{pmatrix}.
$$
This is an exponential interpolation of bounded readings using one auxiliary variable per bond. On equal neighbors the reading is $a$. On unequal neighbors it is $k$ with reference probability $p$ and 0 otherwise. The log of the off-diagonal entry is convex with derivative $a$ at $s=1$, and value 0 at $s=0$. It is at most $as$ throughout. Thus $T_s$ is positive semidefinite, has positive entries and $T_0$ has rank one.

Use $T_1$ except on two opposite bonds of a $2L$ circle where the parameter is $s$. At full strength the mean of a reading given the spins equals $a$ for either neighbor relation. Hence $\Pi_1 X_1=0$ for **every** spin-measurable charge. Choose $Q$ to indicate that all spins agree. It is translation and spin-flip invariant. Put $r=e^{k/2-a}$. By the two eigenvalues,
$$
    p_0(1)=\frac1{2(1+r)^{2L-2}},\qquad
    p_1(1)=\frac2{(1+r)^{2L}+(1-r)^{2L}},\qquad
    z(2L)=1+\left(\frac{1-r}{1+r}\right)^{2L}.
$$
For $k=64$, $L=8192$, $z(2L)>1.9999999995$. Equation (2) gives
$$
 \int_0^1\|\Pi_s X_s\|\,ds \ \ge\
  2\left(\arcsin\sqrt{p_1(1)}-\arcsin\sqrt{p_0(1)}\right)>1.5707963267 .
$$
This rules out an inference from endpoint dilution alone, even with positivity and a rank-one open step. This example makes no assertion about the actual Wilson charge distribution.

## 4. A path-length criterion with a charge subspace

Let $E_s$ be the spectral projector of the scalar generator $L_{0,s}$ on $(0,\lambda)$, working on centered functions. The contour parameters and $B$ are those of [the scalar estimate (5)–(7)](WILSON_SCALAR_FLOW.md#3-a-contour-that-sees-just-the-scalar-modes). Let $J\subseteq[0,1]$ be any measurable set of parameter values where one wants to separate a charge contribution. Take $\Pi_s=0$ off $J$, so **nothing is assumed about the melting of a charge at a cut**. Define
$$
 \mathcal L_Q=\int_J 2\|\partial_s\sqrt{p_s}\|\,ds,\qquad
 \mathcal R=\int_0^1\|E_s(I-\Pi_s)X_s\|\,ds .
$$
Then the normalized partition ratio on the $2L$ time circle satisfies
$$
        \boxed{\quad \arccos(1/\sqrt{z(2L)})\le
                    \sqrt B+\tfrac12(\mathcal L_Q+\mathcal R).\quad}          \tag{3}
$$
There is no assumption that the projections commute.

**Proof.** Denote by $e_s$ the normalized Hilbert–Schmidt matrix of the [two-seam argument](WILSON_SCALAR_FLOW.md#4-only-the-symmetric-sum-of-two-seam-energies). Its speed squared is $C_s=\operatorname{Cov}_s(H_0,H_1)$, and $\langle e_0,e_1\rangle\le1/\sqrt{z(2L)}$. Spherical distance is bounded by curve length. Equivalently differentiate the angle to $e_0$, use the tangency of $e'_s$, and take limits at coincident points. The pointwise contour estimate there gives
$$
 C_s\le\tfrac14\|E_s X_s\|^2+B_s,\qquad
 B_s=\frac{\operatorname{Var}_s H_0+42 b^2 V C_{\rm arc}}{\Phi(\lambda)},
                         \qquad \int_0^1 B_s\,ds\le B .
$$
Take the square root, use $\|E_s X_s\|\le\|\Pi_s X_s\|+\|E_s(I-\Pi_s)X_s\|$ and $\int\sqrt{B_s}\le\sqrt B$. This proves (3). It uses an $L^1$ norm of the low-mode speed, making it possible to pay for a short interval of rapid change. The original squared estimate remains available if it gives a better bound.

**Approximate charge laws.** For an absolutely continuous choice of template square roots $\sqrt{q_s}$ on the same countable alphabet, including a strictly positive Skellam family with varying mean parameter $\mu(s)$,
$$
 \begin{aligned}
 \mathcal L_Q &\le 2\int_J \|\partial_s\sqrt{q_s}\|\,ds+\mathcal D,\qquad
 \mathcal D=2\int_J\|\partial_s(\sqrt{p_s}-\sqrt{q_s})\|\,ds,\\
 \mathcal L_Q &\le\frac{1}{\sqrt2}\int_J|(\log\mu)'|\,ds+\mathcal D
                    \qquad\text{for the Skellam template}.
 \end{aligned}                                                              \tag{4}
$$
The last line uses (1). One can also use the smaller of its displayed upper bound on information and $\mu$ (by conditional expectation of $X+Y-2t$). A probability fit or small total variation at one parameter does not bound $\mathcal D$. No division by a small **actual** sector probability is needed in the approximation error.

### Relaxing within sectors without differentiating their indicators

Here are two sufficient tests for the residual in (3). Each applies pointwise in $s$, suppressing its subscript. Work on the centered space, put $P=\Pi_s$, $R=I-P$, $K=\exp(-\tau L_{0,s})$, $\tau>0$, $r=e^{-\tau\lambda}$. Let $T=RKR$.

1. Starting from $f=RX_s$, for any integer $n\ge1$ one may use
$$
 \|E_s f\|\le\sum_{j=0}^{n-1}r^{-j-1}\|P K T^j f\|
                                  +r^{-n}\|T^n f\|.                           \tag{5}
$$
Indeed $r\|E_s f\|\le\|E_s K f\|$ by spectral calculus. Write $Kf=PKf+Tf$ and iterate. The right side measures returns to the charge subspace and the remaining norm of **one specific function**. The last term cannot simply be omitted.
2. If $\|T\|\le a<r$ and $\|PKR\|\le\epsilon$ then (5) implies
$$
                   \|E_s RX_s\|\le\frac{\epsilon}{r-a}\|RX_s\|.                \tag{6}
$$
A valid choice for $\epsilon$ is $\sqrt{\|P(I-K)P\|}$ since $K$ is a positive contraction and $RK P=R(K-I)P$. For discrete charges a uniform upper bound $p_{\rm jump}$ on the probability of a changed label conditional on its initial label after heat time $\tau$ gives $\|P(I-K)P\|\le2p_{\rm jump}$. Apply the stationary two-point Dirichlet identity to functions of the labels and bound each squared difference by twice the sum of squares, counting only differing labels. One may work with $|Q|$ instead of $Q$ if signs are unnecessary.

In particular a perfectly conserved label in a limiting model costs no leakage in (6), provided $a<r$. For a finite Wilson diffusion a nonconstant sharp label is generally not conserved. Equation (6) has a substantial precision cost. If its ratio is uniformly at most $u$ along the whole path, then $\mathcal R\le u\sqrt{6bV}$. Indeed $\int\|X_s\|^2 ds=\mathbb E_1 H-\mathbb E_0 H\le6 b V$. At $L=8192,b=2.30$, $u=4.5382\cdot10^{-11}$ is sufficient for $\mathcal R\le0.001$. This illustrates why the observable-specific estimate (5) could help.

## 5. Conditional numbers and replay

Take $V=(4L)^3$, $h_2(x)=2\log(1+e^{-x})-\log(1+e^{-2x})$, $x=11$ and
$\theta_*=\arccos(e^{-h_2(x)/4})>0.004086731622$. A sufficient condition is
$$
       \mathcal L_Q+\mathcal R\le2(\theta_*-\sqrt B).                         \tag{7}
$$
It gives $2\log z(2L)\le h_2(11)$. By [the sparse transfer test](WILSON_SPARSE_PURITY.md#2-finite-cubes-including-odd-intermediate-sides) this yields $\gamma_M\ge7.99/(2L)$ for every spatial cube $M\ge4L$ under the transfer hypotheses there.

The table uses $b=2.30$, $\lambda=b c(\log L/(L-1))^2$, with new contour choices in [the verifier](scripts/wilson_seam_charge.py). The allowance is a downward rounding of the right side of (7). The trial column uses the **additional hypotheses**
$$
       \int_J|(\log\mu)'|\,ds\le 2\kappa b/L,\qquad
       \mathcal D+\mathcal R\le0.001 .
$$
It rounds $2\kappa b/(\sqrt2 L)+0.001$ upward. The variation bound is inspired by the endpoint calculation and is **not a deduction from it**.

| $L$ | $c$ | Allowed speed integral | Trial upper bound | Sufficient with these inputs |
|---:|---:|---:|---:|:---:|
|512|96|0.00806440|0.018101|No|
|1024|64|0.00690535|0.009551|No|
|2048|52|0.00549472|0.005276|Yes|
|4096|44|0.00310649|0.003138|No|
|8192|40|0.00263484|0.002069|Yes|
|16384|38|0.00389001|0.001535|Yes|
|32768|35|0.00270020|0.001268|Yes|
|65536|34|0.00418829|0.001134|Yes|

The irregularity at 4096 is a consequence of the different $c$ and contour choices. An unsuccessful sufficient test has no negative implication for the gap. The contour choices improve all eight previous high-mode error bounds at unchanged scalar thresholds.

~~~sh
python3 -B scripts/wilson_seam_charge.py --bits 192
python3 -B scripts/wilson_seam_charge.py --bits 320
~~~

The [record](data/wilson_seam_charge.json) includes the contour tuples $(Q/b,\delta/b,k,y)$, the angle comparisons and the two-state calculation. The [Lean deductions](UnifiedTheory/Audit/WilsonSeamCharge.lean) and [axiom queries](scripts/CheckWilsonSeamCharge.lean) cover 15 finite identities and inequalities. The Poisson argument, disintegration and operator estimates are mathematical proofs outside Lean. The principal missing inputs in a Wilson application are a bound on the charge law along the seam path and the residual slow response. Neither follows from an isolated instanton profile.
