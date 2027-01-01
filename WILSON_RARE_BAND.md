# Rare observations and absolute Wilson transfer energies

[Growing measurements](WILSON_GROWING_RANK.md) · [Sparse links](WILSON_SPARSE_LINKS.md) · [Signed energies in full boxes](WILSON_DENSE_BOXES.md) · [Scattered links](WILSON_SCATTERED_LINKS.md) · [Finite checks](scripts/wilson_rare_band.py) · [Record](data/wilson_rare_band.json) · [Thermal transfer convention](WILSON_PLAQUETTE_COLLECTIVE.md#2-the-positive-mixed-difference) · [Stationary transfer](WILSON_CUT_ROTATIONS.md#1-statement)

For an observation on a cut or a slab of width $o(n)$, total variation decoupling on the ordinary Wilson cube excludes **every variance-normalized function of that observation** from bounded physical energies in the stationary transfer. The function can depend on the mesh and can be concentrated on events of arbitrarily small probability. This includes arbitrary nonlinear functions of any fixed number of real plaquette sums under [the hypotheses of the nonlinear estimate](WILSON_PLAQUETTE_NONLINEAR.md#1-two-forms-of-decoupling). It also covers [a growing number of sums](WILSON_GROWING_RANK.md#4-low-energies-and-rare-events), [sparse link records](WILSON_SPARSE_LINKS.md) and [Boolean tests](WILSON_GROWING_TESTS.md) under their respective hypotheses.

Two distinctions matter. The stationary band uses absolute excitation energies above the Perron state and the reading's own stationary variance. The periodic signed band uses differences of energies. For the latter we prove exclusion with a bound on either absolute energy, or after extra time damping. Section 5 exhibits the obstruction to using total variation alone for the entire signed band. No positive spectral gap follows for unrestricted Wilson observations.

## 1. A bounded test between two low states

Take the positive physical Wilson transfer $T$ on the spatial cube, in Haar coordinates with its top eigenvalue divided out. Write $h>0$ for the normalized Perron eigenfunction. Use a real orthonormal eigenbasis $\psi_i$ of the positive spectral subspace, with $\lambda_i=e^{-E_i}\in(0,1]$, $\psi_0=h$, $E_0=0$. Put $Z_s=\operatorname{Tr}T^s$. These are traces in Perron units. We use
$$
                          1\le Z_n\le Z_{n/2}=O(1)
$$
at fixed physical side, with $4\mid n$. Indeed the [one-reference pressure input A6](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/gap/directions.md#1-input-and-conclusions) at a fixed side below half the tested side bounds the bulk-subtracted trace at $n/2$ by separate monotonicity at the same coefficient. Passing to Perron units can only decrease this bound since the cylinder pressure is at least the bulk pressure. The estimates below display the required trace factors.

Use a slab of $r$ ticks, $0\le r<n/2$, including its two cut configurations $x,y$. Let $d\omega_r$ be the unclosed slab integral in the same transfer units, including endpoint Haar measures and the internal links. Its endpoint kernel is $T^r(x,y)$. Insertion of a mark $F$ gives the kernel $J_F$ with
$$
 \langle u,J_F v\rangle=\int\overline{u(x)}F v(y)\,d\omega_r,\qquad J_1=T^r .
$$
At $r=0$ this is multiplication on the cut. The laws of the slab under the ring of length $n$ and under stationary infinite time are respectively
$$
 d\mu_n=Z_n^{-1}T^{n-r}(y,x)d\omega_r,\qquad
 d\mu_\infty=h(x)h(y)d\omega_r .
$$
Use $\|\cdot\|_{p,n}$ for the former $L^p$ norm. Transfer insertions can first be taken bounded and then treated by truncation. The ordinary Wilson kernels at positive integer times are strictly positive continuous on a compact cut at fixed mesh.

Let $Y$ be a record in this slab. Only the following consequence of total variation is needed. Place its reflected copy $Y'$ across equal free gaps $d=(n-2r)/2$. Suppose
$$
 \|\mathcal L_n(Y,Y')-\mathcal L_n(Y)\otimes\mathcal L_n(Y')\|_{\rm TV}
       \le \tau_n,\qquad \tau_n\to0 ,
$$
using the supremum over tests of modulus at most one. The averaged conditional total variation bound against all links at distance at least $d$ suffices, by projection. A smaller diverging separation threshold also suffices. All conclusions are uniform over any class with this same bound.

For a bounded function $F=F(Y)$ let $F^\circ=F-\mu_n F$. Reflection with conjugation and the equal free gaps give
$$
 Z_n^{-1}\|T^{d/2}J_{F^\circ}T^{d/2}\|_{\rm HS}^2
        \le \tau_n\|F\|_\infty^2 .                                \tag{1}
$$
Indeed the left side is the covariance of the two reflected tests. Subtraction of the product law permits the uncentered sup norm on the right.

Let $P_\theta$ project onto $E_i\le\theta$ for $\theta\ge0$ in ticks. Removing the heat factors on that subspace gives
$$
 \|P_\theta J_{F^\circ}P_\theta\|
       \le \gamma\|F\|_\infty,\qquad
 \gamma=e^{d\theta}\sqrt{Z_n\tau_n}.                               \tag{2}
$$
The proof uses no count of states.

## 2. The stationary variance and arbitrary amplitudes

Use the stationary path law and write $a_u=u(x)/h(x)$, $b_v=v(y)/h(y)$ for unit vectors $u,v$ in the range of $P_\theta$. Both are unit vectors in $L^2(\mu_\infty)$ and
$$
 \|a_u-b_u\|_2^2=2(1-\langle u,T^r u\rangle)\le 2(1-e^{-r\theta}).
$$
Put $\epsilon=\gamma+\sqrt{2(1-e^{-r\theta})}$. The laws of $Y$ weighted in $\mu_\infty$ by $|a_u|^2$ and by $|b_v|^2$ are each within $2\epsilon$ in total variation of $\mathcal L_n(Y)$. To see this for the first, take a test of modulus at most one and subtract its ring mean. Replace $\overline{a_u}a_u$ by $\overline{a_u}b_u$ against this centered test. The cost is at most $2\sqrt{2(1-e^{-r\theta})}$ by Cauchy–Schwarz, and the resulting integral has modulus at most $\gamma$ by (2). For the second law replace $\overline{b_v}b_v$ by $\overline{a_v}b_v$.

Let $F=F(Y)$ be centered and of unit second moment under $|a_u|^2 d\mu_\infty$. Then
$$
 \sup_{v\in\operatorname{ran}P_\theta,\ \|v\|=1}
        |\mathbb E_\infty[\overline{a_u} F b_v]|^2
                      \le \min(1,64\epsilon).                      \tag{3}
$$
Indeed truncate to $F_A=F1_{|F|\le A}$. The weighted mean of $F_A$ has modulus at most $1/A$, so $|\mu_n F_A|\le 1/A+2A\epsilon$. By (2) its contribution to the pairing has modulus at most $1/A+3A\epsilon$. The tail contributes at most the square root of the probability of $|F|>A$ under the **other** endpoint weight $|b_v|^2$. This is at most $\sqrt{A^{-2}+4\epsilon}$ by the two comparisons and Markov's inequality. Take $A=\epsilon^{-1/2}$, or let $A\to\infty$ at $\epsilon=0$. Cauchy–Schwarz always gives one.

In particular take $u=h$ and conjugate the test if needed. Let $\mathsf P$ denote the stationary transfer on $L^2(h^2dx)$ and $\mathsf P_\theta$ its low-energy projection. With $X_t$ the spatial cut, (3) gives
$$
 \boxed{\displaystyle
 \|\mathsf P_\theta\,\mathbb E_\infty[F\mid X_r]\|_2^2
     \le 64\epsilon\,\mathbb E_\infty|F|^2
     \quad\text{if }\mathbb E_\infty F=0.}                         \tag{4}
$$
This applies to every square-integrable function of the record. In particular the fraction vanishes whenever $r\theta\to0$ and $e^{(n-2r)\theta} Z_n\tau_n\to0$. It covers $n\theta$ bounded on a slab of width $o(n)$, and $n\theta\to0$ on macroscopic slabs satisfying the decoupling hypothesis.

There is also **maximal correlation** decay with the entire one-sided future. For $r=o(n)$ and $l\ge c n$ with any fixed $c>0$, the supremum of the absolute correlation of functions of $Y$ and functions of all links from time $r+l$ onward tends to zero. By the Markov property and conditional contraction the squared correlation is at most $64\epsilon+e^{-2l\theta}$. Set $\theta=R/n$, take the mesh limit and then $R\to\infty$. The same proof works for the past.

## 3. A thermal estimate for a rare mark

We next keep the ordinary period-$n$ norm, allowing arbitrary amplitudes there too. For any slab mark, set
$$
 B_F=T^{(n-r)/2}J_F T^{(n-r)/2},\qquad
 m=\lfloor n/r\rfloor\quad(r>0).
$$
We prove the finite estimate
$$
 \boxed{\displaystyle
 \|B_F\|_{\rm HS}\le Z_n\|F\|_{1,n}
       +\sqrt3\,Z_{n/2}\sqrt{\frac{Z_n}{m-1}}\|F\|_{2,n}.}         \tag{5}
$$
At $r=0$ omit the second term. The estimate uses positivity and time reversal and is independent of the observation class.

In the real eigenbasis put $v_i(x)=\lambda_i^{(n-r)/2}\psi_i(x)$. Thus $\langle v(x),v(y)\rangle=T^{n-r}(x,y)\ge0$ by the kernel factorization. The vectors are in $\ell^2$ almost everywhere by the finite trace, and the diagonal identity follows by splitting the positive-time kernel. By the triangle inequality for rank-one matrices,
$$
 \|B_F\|_{\rm HS}\le\int M\,\|v(x)\|\|v(y)\|\,d\omega_r ,
$$
where $M$ is the average of $|F|$ and its time reversal. This replacement uses time reversal of the unclosed integral. At $r=0$ the right side is the first term of (5). In general the product of norms is bounded by the inner product plus the norm of the vector of minors
$$
 d_{ij}(x,y)=v_i(x)v_j(y)-v_j(x)v_i(y),\qquad i<j .
$$
This follows by squaring the exterior product. The inner product again contributes $Z_n\|F\|_{1,n}$.

For the minors, choose finitely many signs $\sigma_{ij}=\pm1$ and form
$$
 H=M\,\operatorname{sign}\Big(\sum_{i<j}\sigma_{ij}d_{ij}(x,y)\Big),
$$
where the sum runs over the chosen pairs and $\operatorname{sign}(0)=0$. It is real and odd in time reversal, so $J_H$ is skew adjoint. Place $m$ translates of $H$ consecutively along the ring. The interiors do not overlap. For every pair with free gaps $a,c\ge0$, $a+c=n-2r$, the ordinary correlation is
$$
 -Z_n^{-1}\sum_{i,j}|(J_H)_{ij}|^2\lambda_i^a\lambda_j^c
 \ \le\ - Z_n^{-1}\|T^{(n-2r)/4} J_H T^{(n-2r)/4}\|_{\rm HS}^2 .
$$
Pair the transposed entries and take their arithmetic-geometric mean. This also holds with a zero gap by the ordinary gluing of the shared cut. For a zero gap include a basis of the null space in the sum if necessary, with $T^0=I$. Those terms can only make the correlation more negative. The nonnegative second moment of the sum of the $m$ marks gives
$$
 \|T^{(n-2r)/4} J_H T^{(n-2r)/4}\|_{\rm HS}
                \le \sqrt{Z_n/(m-1)}\,\|F\|_{2,n}.                 \tag{6}
$$

Write $A$ for the matrix on the left of (6). By skew symmetry and Cauchy–Schwarz,
$$
 \begin{aligned}
 \int M\left|\sum_{i<j}\sigma_{ij}d_{ij}\right|\,d\omega_r
   &=2\sum_{i<j}\sigma_{ij}(\lambda_i\lambda_j)^{n/4}A_{ij}\\
   &\le Z_{n/2}\|A\|_{\rm HS}.
 \end{aligned}
$$
Indeed the squared weights sum to at most $Z_{n/2}^2/2$ and the upper triangle contains half the squared matrix norm. For independent uniform signs the mean absolute signed sum is at least $(\sum d_{ij}^2)^{1/2}/\sqrt3$, by interpolation between its second and fourth moments, the fourth at most three times the squared second. Average over the signs and exhaust the pairs by monotone convergence. This proves (5). Bounded truncation and the same estimates for the differences extend the proof to $L^2$ marks.

## 4. Which thermal bands are controlled

Take $F(Y)$ with $\mu_n F=0$ and $\|F\|_{2,n}=1$. Write
$$
 \Delta_F=Z_n^{-1/2}\|B_F\|_{\rm HS}.
$$
For any $A>0$, (1) bounds the contribution of the centered truncation $F_A-\mu_n F_A$ by $A\sqrt{\tau_n}$ since the extra heat factors are contractions. Apply (5) to the centered tail, whose $L^1$ norm is at most $2/A$ and $L^2$ norm at most one. Consequently
$$
 \Delta_F\le A\sqrt{\tau_n}+2\sqrt{Z_n}/A+
                          \frac{\sqrt3\,Z_{n/2}}{\sqrt{m-1}} .      \tag{7}
$$
As before the last term is zero on a cut. In particular $\Delta_F\to0$ uniformly for $r=o(n)$, by choosing $A=\tau_n^{-1/4}$ with the limiting convention at zero.

Let $d\nu_F(i,j)=|(J_F)_{ij}|^2\lambda_j^{n-2r}/Z_n$ be the touching thermal spectral weights with signed tick energy $E=E_i-E_j$. They have total mass at most one by ordinary Cauchy–Schwarz at touching slabs. Then
$$
       \Delta_F^2=\int e^{-nE_j-(n-r)E}\,d\nu_F(i,j).
$$
In particular for any $R,\theta\ge0$,
$$
 \nu_F(E\le\theta,\ nE_j\le R)
                    \le e^{R+(n-r)\theta}\Delta_F^2.              \tag{8}
$$
For the other index put $\alpha=(n-2r)/(n-r)$. Take the geometric mean with powers $\alpha,1-\alpha$ of the integrand defining $\Delta_F^2$ and $e^{-(n-2r)E}$. The $E_j$ terms cancel, giving $e^{-\alpha n E_i}$. Hölder and the opposite touching bound $\int e^{-(n-2r)E}d\nu_F\le1$ yield
$$
              \nu_F(nE_i\le R)\le (e^R\Delta_F^2)^\alpha .
$$
Thus the restricted band vanishes for either absolute energy restriction when $n\theta$ is bounded and $r=o(n)$.

A second formulation adds $\ell$ free ticks to the thermal period at fixed spatial geometry and coupling. For the same mark the weights are multiplied by $(Z_n/Z_{n+\ell})e^{-\ell E_j}$. Thus for $\ell>0$,
$$
 \nu_F^{(n+\ell)}(E\le\theta)
   \le\frac{Z_n}{Z_{n+\ell}}
             \big(e^{(n-r)\theta}\Delta_F^2\big)^{\min(1,\ell/n)}. \tag{9}
$$
Use Hölder on the original restricted measure for $\ell<n$ and monotonicity of the multiplier for larger $\ell$. Centering again in the longer ring can only reduce the bound, as subtracting its mean removes the constant component of the diagonal terms. For $r=o(n)$, $\ell\ge c n$ and $n\theta$ bounded the right side vanishes. Here the normalization remains the original period-$n$ variance. Equation (4) uses the stationary variance itself.

## 5. Two limitations of the transfer argument

The following are positive symmetric two-state transfers, illustrating limitations of the abstract hypotheses. Let
$$
 h=(\sqrt{1-p^2},p),\qquad u=(-p,\sqrt{1-p^2}),\qquad
 T=hh^{\mathsf T}+\lambda uu^{\mathsf T},\qquad p=e^{-n}.
$$
For $0<\lambda<1$ every kernel entry is positive, the eigenvalues are positive and $Z_s\le2$ at all positive times. A binary record of probability $q\to0$ has total variation dependence at most $4q$ against any exterior, by conditioning on the record.

* Take $\lambda=e^{-1}$ and record the second state on a single cut. Its ring probability is $q=(p^2+\lambda^n(1-p^2))/Z_n\sim e^{-n}$. The centered indicator normalized by $\sqrt{q(1-q)}$ has a transition from $u$ to $u$ with signed energy zero and weight $\lambda^n(1-p^2-q)^2/[Z_n q(1-q)]\to1$. Both absolute energies diverge in physical units.
* Take $\lambda=e^{-a/n}$, $a>0$, and $r/n\to c\in(0,1/2)$. Record whether the slab endpoints differ. The ring probability is $2T^r_{01}T^{n-r}_{10}/Z_n=O(p^2)$. The stationary probability is $q_\infty=2p^2(1-p^2)(1-\lambda^r)$. For the centered indicator normalized in this stationary law, the squared matrix entry from $h$ to $u$ is
$$
 \frac{(1-2p^2)^2p^2(1-p^2)(1-\lambda^r)^2}
      {q_\infty(1-q_\infty)}
       \ \longrightarrow\ \tfrac12(1-e^{-ac}) .
$$
Thus the width restriction in (4) matters for this level of generality. These examples concern general transfer rings. For specific Wilson threshold observations the [local randomization argument](WILSON_EXPONENTIAL_TESTS.md) does control the entire signed band after ordinary variance normalization, including rare outputs.
