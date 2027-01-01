# A thermal energy bound with two information subtractions

31 December 2026 · Exact finite argument and conditional application · [Energy quantile](WILSON_WINDOW_QUANTILE.md#1-result) · [One-sided cap](WILSON_ALIGNMENT_TRACE.md) · [Finite replay](scripts/check_wilson_alignment.py) · [Formal algebra](UnifiedTheory/Audit/WilsonAlignment.lean)

## 1. The finite quantities

Let $N=PD=2n$ be the time period in ticks. For this note subscripts on the kernels and arguments of $z,z_0$ count **ticks**, and $E$ remains physical energy. Work on the ordinary isotropic $SU(2)$ Wilson cube with its actual coefficient and all electric sectors. Write $K_u$ for $u$ powers of the Perron-normalized gauge-projected transfer, $z(u)$ for the trace and $z_0(u)$ for the trace restricted to the exact zero spatial momentum. Put $Z=z(N)$, $Y=\log Z$. Under the periodic law the spatial cuts $X_u$ have the densities
$$
 \mu(x)=K_N(x,x)/Z,\qquad
 p_u(x,y)=K_u(x,y) K_{N-u}(x,y)/Z
$$
for a single cut and a pair at separation $u$. Write $\overline F$ for the uniform average of $F(x,V_h y)$ over fine spatial translations. Use probability slice Haar throughout. The kernels at positive integer times are real, symmetric and strictly positive on this finite regulator. Put
$$
 H_u=\mathbb E\log K_u(X_0,X_u),\quad
 A_u=D_{\rm KL}(p_u\Vert\bar p_u),\quad
 I_n=D_{\rm KL}(p_n\Vert\mu\otimes\mu).
$$
Thus $A_u$ measures only the information about a hidden spatial translation, whereas $I_n$ counts all dependence of opposite cuts. The first definition includes $u=N$ using $X_N=X_0$. Fix $1\le j<n$, for example $j=N/4$. Define two probability densities
$$
      a=K_j,\qquad
      \nu=\frac{a}{\bar a}\bar p_j,\qquad
      q=\frac{\bar a^2}{z_0(2j)} .
$$
Indeed $\bar p_j/\bar a$ is invariant under translations of $y$, so integrating it against $a$ is the same as integrating against $\bar a$. The normalization of $q$ follows by squaring the projected transfer. It is the law of the two opposite cuts on the shorter ring with a translation average in each half, taken before normalization.

## 2. Information bounds on the log kernel differences

The first comparison is
$$
 H_j-H_n\le C_1,\qquad
 C_1=\log z_0(j)+A_j-\frac{I_n+Y}{2}.                              \tag{1}
$$
To see this, $D_{\rm KL}(p_j\Vert\nu)\ge0$ gives $\mathbb E_{p_j}\log(a/\bar a)\le A_j$. Positive semidefiniteness of the projected kernel gives $\bar a(x,y)^2\le\bar a(x,x)\bar a(y,y)$. Write $M=\int\mu\log\mu$. Both endpoints have marginal $\mu$, so
$$
 \mathbb E_{p_j}\log\bar a(x,y)
 \le \int\mu(x)\log\bar a(x,x)\,dx
 \le M+\log z_0(j)
$$
by Jensen applied to $\bar a(x,x)/\mu(x)$. Finally $2(H_n-M)=I_n+Y$ by $p_n=K_n^2/Z$. These give (1).

A separate identity uses a later clock in the zero sector,
$$
 \boxed{\begin{aligned}
 H_j-H_{N-j}
   &= A_j+\log z_0(2j)-Y\\
   &\quad -2D_{\rm KL}(p_j\Vert\nu)-D_{\rm KL}(\bar p_j\Vert q)
     =:C_2 .
 \end{aligned}}                                                     \tag{2}
$$
Indeed $D_{\rm KL}(p_j\Vert\nu)=A_j-H_j+\mathbb E_{p_j}\log\bar a$, and
$$
 D_{\rm KL}(\bar p_j\Vert q)
 =H_j+H_{N-j}-Y-A_j-2\mathbb E_{p_j}\log\bar a+\log z_0(2j)
$$
because $\log\bar a$ and $\log\bar p_j$ are invariant. Substitution proves (2). Each subtracted divergence can be replaced by any certified lower bound for an upper test, including its value on a coarser observation by data processing. For instance the last subtraction can charge a discrepancy between the long ring with hidden spatial alignment and the shorter projected ring that is visible with a single binary observation. The first compares the actual relative spatial position to the posterior from the shorter of the two paths, with the orbit kept fixed.

## 3. The slope at the middle of the ring

For $1\le u<N$ write $d_u=H_u-H_{u+1}$. These numbers are nonnegative and nonincreasing. Here are the finite details behind the [discrete entropy identity](WILSON_THERMAL_BOUND.md#5-proof-of-the-sandwich). Let $\psi$ be the positive Perron vector. Given $X_0=x$ and $X_{u+1}=z$, the first step has density $K_1(x,y)K_u(y,z)/K_{u+1}(x,z)$. Compare it to the stochastic transition $K_1(x,y)\psi(y)/\psi(x)$. The mean conditional divergence equals $d_u$ by stationarity, including the bridge with $u+1=N$. Revealing $X_{u+1}$ instead of just $X_{u+2}$ increases that mean by
$$
           d_u-d_{u+1}=I(X_1;X_{u+1}\mid X_0,X_{u+2})\ge0
$$
for $1\le u\le N-2$, by conditional independence on the two arcs. Equivalently expand the two bridge densities.

The joint laws at lags $n-1$ and $n+1$ coincide. Jensen thus gives
$$
  d_{n-1}+d_n
    =\mathbb E_{p_{n-1}}\log\frac{K_{n-1}}{K_{n+1}}
    \ge -\log\frac{z(N+2)}{z(N)}=:\rho .                           \tag{3}
$$
The mean of the inverse ratio here is exactly $z(N+2)/Z$. In particular $d_{n-1}\ge\rho/2$. There are $n-j$ terms of at least this size in $H_j-H_n$. For $H_j-H_{N-j}$ retain $d_{n-1}+d_n$ and the $n-j-1$ earlier terms. Consequently
$$
  0\le \rho\le
  \min\left(\frac{2C_1}{n-j},\frac{2C_2}{n-j+1}\right).             \tag{4}
$$
The two ratios can be used separately.

With $p_i=e^{-PE_i}/Z$ the actual thermal weights, for $H>0$,
$$
 \boxed{\displaystyle
  \epsilon(H)=\Pr_p(E_i>H)
    \le\frac{1-e^{-\rho}}{1-e^{-2H/D}}
    \le\frac{\rho}{1-e^{-2H/D}} .}                                  \tag{5}
$$
This is Markov's inequality on $1-e^{-2E_i/D}$. Nothing here differentiates a fractional power of a positive kernel or assumes positivity of such a power.

## 4. Consequence and choice of scales

Take $j=N/4$ with $4\mid N$, $0<\delta\le1$, and physical time $s\sim\alpha\log P$ with even $sD$. On arbitrarily large retained periods with arbitrarily late meshes there, assume jointly
$$
    \log z_0(sD)\le P^{1-\delta+o(1)},\qquad
                  \min(C_1,C_2)\le P^{2-\delta+o(1)}.                \tag{6}
$$
Equation (4) gives $D\rho\le P^{1-\delta+o(1)}$. Take $H=(1+D\rho)\log P$. At sufficiently late meshes $2H/D\le1$, giving $1-e^{-2H/D}\ge H/D$. Thus $\epsilon(H)\le 1/\log P$ and $H\le P^{1-\delta+o(1)}$. This is exactly the threshold in [the energy quantile proof](WILSON_WINDOW_QUANTILE.md#1-result), and hence under its detector and reconstruction hypotheses
$$
                              m\ge3\delta/\alpha .                  \tag{7}
$$
Bounds in (6) remain open on the required Wilson trajectory. The [one-sided cap argument](WILSON_ALIGNMENT_TRACE.md) only tests a quantile of the displacement information. It can tolerate rare extreme values. Equations (1)–(2) instead allow cancellations in a mean. All quantities use the same coupling and spatial lattice.

## 5. Why subtracting all persistent alignment would be unsafe

A tempting replacement for the second bound in (6) would use $A_{N/4}-A_{N/2}$ alone. The following positive transfer family rules out deducing the energy quantile from that replacement by positivity, translation symmetry and temporal gluing alone.

Take $L=PD$ states on a cycle with its translation action, $\Pi$ the uniform projection, and let
$$
      K_u=\Pi+e^{-Bu/D}(1-\Pi),\qquad B=P^2 .
$$
The zero-momentum trace is one at every clock. At fixed $P$ and $D\to\infty$ the thermal weight at energy $B$ is $(L-1)e^{-PB}/(1+(L-1)e^{-PB})\to1$. At both tested lags $u$, the probability of a mismatch between the two states is
$$
 \eta_u=
 \frac{(L-1)(1-e^{-Bu/D})(1-e^{-B(P-u/D)})}
      {L(1+(L-1)e^{-PB})}=O_P(1/L).
$$
The displacement is uniform among nonzero elements given a mismatch, and $\bar p_u$ is the uniform product law. Thus $A_u=\log L-h_2(\eta_u)-\eta_u\log(L-1)$, with binary entropy $h_2$ in nats. The difference of the two alignment informations tends to zero. In contrast $H_{N/4}-H_{N/2}\to PB/4$ because the off-diagonal probabilities give a vanishing contribution to each log kernel expectation. This family has no Wilson locality or four-dimensional isotropy. It is a counterexample to a proposed intermediate inference, with no implication that the physical gap fails.

## 6. Scope of checks

[Lean](UnifiedTheory/Audit/WilsonAlignment.lean) checks the finite change of measure, scalar entropy identities after expansion, monotone sum, central slope and energy-tail algebra. The [numerical replay](scripts/check_wilson_alignment.py) includes general positive translation-invariant matrices and a high-precision evaluation of the counterexample. Neither supplies the asymptotic input (6).
