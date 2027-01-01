# Repeated Wilson block updates on the conditional Maxwell modes

28 December 2026 (New York) · Proof for review · [Curl projections](WILSON_MAXWELL_BLOCK_PROJECTION.md) · [Geometry](WILSON_CONDITIONAL_BLOCK_COMPARISON.md)

## 1. One update on a dense set

Use [strong convergence (2)](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space) on the modes of the outer bare cube. For a limiting subcube $Q$ let $C_Q$ be its orthogonal curl projection. Let $\mathcal P_Q$ denote conditional expectation in the Gaussian space given all $W(z)$ with $C_Qz=0$. For $P_U$ the true Wilson conditional expectation off the subcube links, in either convention of the curl projection note, we have
$$
 \boxed{\displaystyle
       g_B\longrightarrow g\quad\implies\quad
                    P_U g_B\longrightarrow\mathcal P_Q g .}         \tag{1}
$$
To prove this first take the links $F'$ touching the subcube and the input $\exp(i f_v)$ for finite $v$. Factor the conditional expectation as
$$
        P_{F'}\exp(i f_v)
           =\exp(i P_{F'} f_v)\ P_{F'}\exp(i D_{F'} f_v).
$$
The first factor converges strongly to $\exp(iW((1-C_Q)v))$ by [the linear conclusion (3)](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space), using linear approximants and the one-Lipschitz property of the exponential on imaginary arguments. For the second, we have
$$
     \|P_{F'}\exp(i D_{F'} f_v)-\exp(-\|C_Qv\|^2/2)\|_2\to0.
$$
Indeed replace $D_{F'} f_v$ by finitely many aligned inner modes using [the first assertion of (2)](WILSON_NESTED_RELATIVE_MODES.md#2-a-map-between-lists-of-modes). This costs at most the $L^2$ error by contraction. For each fixed truncation the [actual conditional normal limit](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients) applies uniformly to the exterior-dependent orthonormal color choices, except at exteriors of negligible probability. The scalar conditional characteristic function converges in $L^2$ to the corresponding Gaussian value. Finally remove the truncation, using $\|T_Qv\|^2=\|C_Qv\|^2$. The product thus converges to
$$
                     e^{-\|C_Qv\|^2/2}\exp(iW((1-C_Q)v)),
$$
which is precisely the Gaussian conditional expectation by independence of orthogonal Gaussian components.

This proves (1) on the generating exponentials for touching links. The nested projection norm identity in the linear proof applies also to complex exponentials and gives the same statement for intermediate $U$ between inner and outer touching sets of the same limiting shape. The linear terms already satisfy (1). Use linearity, the convergence definition and the norm-one bounds of all conditional expectations for general inputs. In particular approximation of a varying input only costs its $L^2$ distance before applying the projection.

## 2. Products and heat

For any fixed finite list of these updates, all words converge on strongly convergent inputs by induction. For
$$
        K_B=\sum_i(1-P_{U_i}),\qquad
                \mathcal K=\sum_i(1-\mathcal P_{Q_i})
$$
we obtain
$$
           F(K_B)g_B\longrightarrow F(\mathcal K)g
$$
for every continuous scalar $F$ on $[0,N]$, where $N$ is the number of updates. Indeed both positive operators have norm at most $N$. Approximate uniformly by polynomials and use boundedness of the input norms. This includes $e^{-tK_B}$ at any fixed time, and gives convergence of spectral measures against continuous functions. Spectral intervals whose endpoints have zero limiting mass are then covered by approximation from above and below.

The finite-dimensional distributions of the selected outer readings under stationary conditional resampling also converge at any fixed number of steps, deterministic or with independently chosen update indices. For a proof use joint characteristic functions, applying conditional transitions successively from the last step backwards. Multiplication by $\exp(i f_v)$ preserves the stated convergence to multiplication by $\exp(i W(v))$. One can use just exponential approximants at every multiplication, since they are dense and their products correspond to addition of finite vectors. Use the initial equilibrium expectation for the last inner product. For Poisson resampling at unit rate per block use the exponential of $-tK_B$ in the same argument. The limiting chain replaces $C_Q$ components by independent Gaussian values and leaves the orthogonal complement unchanged. The Poisson time here is a resampling clock.

## 3. Restrictions of the convergence

Strong convergence here tests one Gaussian subspace of the asymptotic Wilson readings. Arbitrary varying bounded functions need not have approximations of the form in [the definition](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space). Thus this result alone cannot transfer a lower gap bound from the Gaussian chain to all the Wilson tests. It does transfer a necessary condition on any proposed Wilson rate by applying it to bounded functions of the specified modes. The same caveat applies to growing numbers of updates or times diverging with $B$ in the absence of additional estimates.

All cube sizes in this statement are polynomial in $B$ and the means are conditional on the true exterior of the largest cube. No statement about evolution in physical time follows here.

