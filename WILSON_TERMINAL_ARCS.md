# Changing the periods in a local Wilson measurement

25 December 2026 AST · Proof for review · [Local comparison](WILSON_TERMINAL_LOCAL_LAW.md) · [Spectral consequences](WILSON_TERMINAL_SIGNAL.md)

## 1. An identity without any blocking assumptions

Fix three spectator periods and let $Z_L$ be the Wilson partition function with remaining period $L$. Write $K_n$ for the symmetric $n$-tick kernel of the Wilson transfer in that direction, including half the spatial action on the two cuts and integrating the intervening links. Thus $Z_L=\operatorname{Tr}K_L$. At any finite coefficient the kernels for $n\ge1$ are strictly positive pointwise. Consider the full marginal $\mu_L$ on a closed arc of length $a$ including its two end cuts, as in [the arc test](WILSON_ARC_CALIBRATION.md#2-the-test-on-a-single-cube).

For $L\ge L'=2a$ and end cuts $X,Y$,
$$
 \frac{d\mu_L}{d\mu_{L'}}=
       \frac{Z_{L'}}{Z_L}\frac{K_{L-a}(Y,X)}{K_a(Y,X)},\qquad
 \boxed{\displaystyle
 \mathbb E_{\mu_{L'}}\left(\frac{d\mu_L}{d\mu_{L'}}\right)^2
             =\frac{Z_{L'} Z_{2L-L'}}{Z_L^2}.}                    \tag{1}
$$
Indeed the interior weight on the arc is unchanged. Integrating out its interior in the second moment leaves $K_a(X,Y)K_a(Y,X)/Z_{L'}$, so both denominators cancel by symmetry. The remaining integral of the squared kernel gives the trace. Independent additional coins shared in law between the two experiments do not change (1).

If $L'$ is odd take an arc of length $\lfloor L'/2\rfloor$. For this length we will only need the case $L=L'$ where the derivative is one. In applications $L'$ is a multiple of $D=2^j$ and hence even for $j\ge1$.

## 2. A pressure estimate with a small constant per final site

Assume the inputs of [the local comparison, §2](WILSON_TERMINAL_LOCAL_LAW.md#2-exact-inputs-to-this-deduction), including that the removed scalar $K_j$ in that paper has log proportional to site count with coefficient independent of volume. This is the normalization in (2) of [the marked flow](WILSON_SYM27_MARKED_FLOW.md). Here $K_n$ of §1 only denotes a transfer kernel. Set $\ell=\log b$ for the coefficient $b=b_j$ and let $L_\mu$ be the fine periods. Put
$$
  m_\mu=\lfloor L_\mu/D\rfloor,\qquad M=\prod_\mu m_\mu,\qquad
       H(L_1,L_2,L_3,L_4)=\log Z_B(\mathbf L)-f_B\prod_\mu L_\mu,
$$
where $f_B$ is the infinite-volume log integral per fine site in the same normalization. For all sufficiently large $b$ and $\min m_\mu\ge C_* b$,
$$
                     0\le H(\mathbf L)\le C M/\ell.                 \tag{2}
$$

First suppose all periods are multiples. Use (10) and the uninserted upper estimate following (13) of the local comparison. For a partition into open boxes $Q$ there,
$$
      \left|\log Z_B(\mathbf L)-\log K_j^{\rm scalar}
                                  -\sum_Q\log Z_Q\right|\le C M/\ell.
$$
For every integer $k$ repeat the **identical partition** $k$ times along each axis. The two subtracted terms on this new torus are exactly $k^4$ times the previous ones. Divide by $k^4$ and send $k$ to infinity. The error in (2) for compatible sides is at most twice the comparison error.

For the existence of the limit and extension to arbitrary sides use the ordinary positive Wilson transfer. The function $\log Z_B(\mathbf L)/\prod L_\mu$ decreases weakly in each period by monotonicity of the $\ell^p$ norms of the transfer eigenvalues. It is bounded below at fixed $B$ by the bounded action per site. Every sequence with minimum period tending to infinity has limit its infimum. For the upper bound at arbitrary periods compare to the rectangle with every period rounded down to $D m_\mu$ and multiply by $\prod L_\mu$. The volume ratio is bounded. This proves (2).

There is a further small factor available in (1). Suppress the spectator periods, which can be arbitrary in the indicated range. Let $z(n)=Z_n/\lambda_0^n$ with $\lambda_0$ the maximal transfer eigenvalue. We have $0\le\log z(n)\le H(n)$ by the limit in the varying direction with spectators fixed. The function $\log z(n)$ is convex and decreasing. Put $L'=D\lfloor L/D\rfloor$ and assume $\min m_\mu\ge 4 C_* b$. Thus
$$
 \begin{split}
  0\le\log\frac{Z_{L'}Z_{2L-L'}}{Z_L^2}
    &\le\log z(L')-\log z(L)\\
    &\le\frac{2(L-L')}{L'}\log z(L'/2)
      \le\frac{C M}{m_{\rm axis}\ell},                              \tag{3}
 \end{split}
$$
where $m_{\rm axis}=L'/D$. The linear term cancels in the first line. The second line uses the earlier secant and (2). It suffices even to use $C M/\ell$ in what follows.

## 3. Matching a rectangular array of readings

Fix a finite pattern as in [the local law (1)](WILSON_TERMINAL_LOCAL_LAW.md) or the single scalar $Y$ there. At arbitrary periods evaluate the forward rule only on the ancestor sets needed by the requested pattern. Use the integer cover, with a fixed origin for the successive grids. Read the fine links in an embedded rectangle and use one independent random variable per decision, shared when two evaluations request the same decision. This is well defined on the union for the arrays below by [the finite support argument](WILSON_TERMINAL_SIGNAL.md#3-returning-to-a-bounded-reading-of-the-original-field). In particular no pinning or mark process on an entire incompatible torus is needed.

Place the centers on the $D$-grid in a rectangle $J$ of $\lfloor m_\mu/4\rfloor$ consecutive grid sites in each direction. Its size is at least $c M$. All input links needed for the array fit inside a product of arcs of lengths $D m_\mu/2$, with room to spare for each fixed pattern if the threshold on the sides is large enough. Use those same coordinates in all intermediate rectangles. Let $\mathbb E_*$ denote the law with all periods rounded down to $D m_\mu$ and the same coins. Successive Cauchy–Schwarz in (1) gives for every bounded real test $U$ on the array and every real $t$
$$
       \log\mathbb E_{\mathbf L} e^{tU}
          \le C M/(\ell\min m_\mu)
                       +\tfrac1{16}\log\mathbb E_* e^{16tU}.         \tag{4}
$$
The spectators in each application already have their required periods for that step. We can use the same inequality with second moment one if a side has not changed. At depth zero no changes are required.

Apply (4) with the following two choices.

* For fixed patterns take $U=\sum_{y\in J}(H_y-h_j)$ with $h_j$ its infinite Gaussian mean. The proof of (15) of the local comparison holds with this sum. The count of crossing terms can only decrease, the Lipschitz constant is still at most $C_H\sqrt M$, and the coupling to each infinite Gaussian restriction centers only the terms actually kept. The mean error remains bounded by $C_H M/\sqrt\ell$ by Cauchy–Schwarz. Take $t=\pm1/(16\sqrt\ell)$. Jensen and translation invariance, including the common distribution of local coins at every grid site, give
$$
             |\mathbb E_{\mathbf L}H_y-h_j|\le C_H/\sqrt\ell.       \tag{5}
$$
* For $Y$ take $U=\varphi(Y_J)-\mathbb E\varphi(Z_J^{\rm all})$, where the proxy is from the rounded torus, and $\varphi$ has Lipschitz constant one for the sum of absolute coordinate differences. The proof of (17) there bounds the last log in (4) by $C M/\ell$ at the same two choices of $t$, since we may ignore the unused coordinates. Thus the distance in the coupling of the arrays is at most $C M/\sqrt\ell$ in expected sum of absolute differences. Average over the selected grid times in $J$ and translate the observed slice. With $V=\prod_{i=1}^3 m_i$ this gives a fixed rectangular subset $J_s$ of at least $c V$ spatial sites in a single layer with
$$
   \mathbb E\sum_{x\in J_s}|Y_{(x,0)}-Z_x|^2\le C V/\sqrt\ell,\qquad
   \log\mathbb E e^{q\cdot(Z-\mathbb E Z)}\le C|q|^2.               \tag{6}
$$
As in that argument keep just the proxy of the selected slice. No stationarity of the independent box comparison is needed.

## 4. Consequences for the actual spectrum

Equations (5) and (6) supply both inputs used in [the signal proof](WILSON_TERMINAL_SIGNAL.md). The measured scalar $f$ for a single center is the conditional mean over the locally generated coins. Its translates are well defined on the original Wilson torus. Use (5) on the two fixed displacements there. For the finite time argument simply set $P=L_4/D$, which may be real since each actual clock shift has integral tick count. Letting the time period tend to infinity gives (6) on the stationary cylinder by compactness at each fixed spatial torus. Pack disjoint cones in $J_s$, giving at least $c_r V$ sites. All subsequent rank and mutual information arguments use just this subset. Consequently **all conclusions of the signal proof hold for arbitrary integer periods with sufficiently large minimum quotient**, with floors in the definition of $V$.

In fact fix any $q>0$, however small. Keep the scale $D=2^j$ selected at $b^\dagger$ there. Choose a fixed integer $a\ge0$ and perform the comparison at $j-a$ instead. Its parameter $b_{j-a}$ is bounded above by $b^\dagger+C(1+a)$ and below by $b^\dagger-C+\sigma a$ by the compensated decrease. Every threshold needed above is met on $\min L_\mu\ge qD$ once $2^a q$ is large compared with $b^\dagger+C(1+a)$ and the fixed geometry. Indeed (5)–(6) and the two fixed displacements use constants uniform in the terminal parameter above a fixed threshold. We assume $j\ge a+1$. The result on sending time to infinity for $\min_{i\le3}L_i\ge qD$ includes
$$
 \boxed{\displaystyle
   \gamma_B^0(\mathbf L)\le \frac{v_q}{D},\qquad
   \log z_0(t)\ge c_q\prod_{i=1}^3 (L_i/D)\ e^{-C_q t/D},\qquad
   \#\{E_{\rm tick}^0\in[u_q/D,v_q/D]\}\ge c_q\prod_{i=1}^3(L_i/D).}
                                                                    \tag{7}
$$
Count multiplicities. The constants $u_q,v_q$ can be taken as $2^a u,2^a v$ with the common band constants of the signal proof. The factor $2^a$ has been included also in the decay constant. The readings have radius at most $r2^{-a}$ in the **same** length units. These consequences remain conditional on the input estimates. In particular (7) gives no exclusion of states below the band.


## 5. Checks and scope

[The finite tests](scripts/wilson_terminal_signal.py) use exact rational kernels for the second moment in (1). They also check curl restrictions, the signs of the covariance comparisons and the open-box link Laplacian in [the local proof](WILSON_TERMINAL_LOCAL_LAW.md), Maxwell coefficients by quadrature, and the proxy information bound on a separate finite channel. See [the saved record](data/wilson_terminal_signal.json). [The Lean file](UnifiedTheory/Audit/WilsonTerminalSignal.lean) checks 20 finite implications including the determinant identity, the projected rank, the entropy optimization, the summed kernel cancellation and the secant estimate. [Axiom checks](scripts/CheckWilsonTerminalSignal.lean) use the usual Lean kernel. These tests do not verify the analytical inputs or the continuum passage.

