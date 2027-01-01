# From the derivative tests to cancellation in the actual Wilson integral

27 December 2026 (New York) · Proof for review · [Cell square](WILSON_BOCHNER_CELL_SQUARE.md) · [Local estimate](WILSON_MESOSCOPIC_BOCHNER_GAP.md)

## 1. Setup

Take the four-dimensional sequence of smooth equivariant horizontal fields of [the integrated estimate](WILSON_INTEGRATED_BOCHNER.md), satisfying its support, periods and norm condition (3). Assume $\mathcal B_b(f)$ is bounded above, so (4) there holds. Write $\Lambda_L$ for the infimum of the ordinary continuum Dirichlet quotient
$$
              \frac{\int_{(0,L)^4}|\nabla v|^2}
                   {\int_{(0,L)^4}|v|^2}
$$
on nonzero divergence-free $H^1_0$ lists with four direction labels and three colors. Let $a_n,c_n$ denote the constants in [the transverse square (2)–(3)](WILSON_BOCHNER_CELL_SQUARE.md). Then for every fixed $n$
$$
            \boxed{\displaystyle
                 \liminf_{b\to\infty}\mathcal B_b(f)
                                        \ge \Lambda_L+\gamma_n ,}     \tag{1}
$$
where $\gamma_n$ is (5) of that calculation. In particular sending $n\to\infty$ removes the entire constant loss.

## 2. A combined derivative test

Let $N=\nabla^{\rm conf}f$, $M_k$ be [the vertical test](WILSON_VERTICAL_BOCHNER_COST.md#2-a-bounded-range-dual-test), and $\mathcal T_{b,n}$ the test [in the original frames](WILSON_LOCAL_DERIVATIVE_TESTS.md#1-a-centered-finite-filter) with the coefficients (1) of the transverse square. Use
$$
   \|N\|_{\rm HS}^2\ge
      2\langle N,M_k+\mathcal T_{b,n}\rangle_{\rm HS}
                          -\|M_k+\mathcal T_{b,n}\|_{\rm HS}^2 .
$$
For each fixed $n,k$ the expected mixed term between the two tests tends to zero by [the frozen coefficient comparison §3](WILSON_VERTICAL_BOCHNER_COST.md#3-constant-field-fourier-value). Indeed the transverse filter annihilates the gradient symbol in both link labels and every term of the frozen $M_k$ has that factor on one side. The expected squared norm of $\mathcal T_{b,n}$ tends to $a_n$ by the same finite stencil comparison and (2) of the transverse square. In fact here the transport in each block is an isometry and the frozen input uses one $f(y)$ per column, so the norm follows directly from the sum over offsets.

Apply [the integrated derivative pairing (2)](WILSON_TRANSVERSE_BOCHNER_PAIRING.md#1-choice-of-finite-tests-and-statement) with this $n$, and then take $k\to\infty$ using [the exact vertical test limits (3)](WILSON_VERTICAL_BOCHNER_COST.md#3-constant-field-fourier-value). With $q=\delta f/h$ in the regular gauge and $Y_n(X;f)$ the local filter in the same gauge, this gives
$$
   \liminf_b\mathcal B_b(f)\ge
       2+12G_4-\tfrac12-a_n
       +\liminf_b\mathbb E\left[
             b H_U(f)+2{\bf1}_{\mathscr G}
                              \langle q,Y_n(X;f)\rangle\right].        \tag{2}
$$
All integrations by parts precede regular-event restrictions. In particular no derivative of a cutoff on rough fields enters this inequality.

## 3. Deterministic lower bound on selected realizations

On a regular sample use the form
$$
        J_{b,n}(f)=bH_U(f)+2\langle q,Y_n(X;f)\rangle
$$
on exactly horizontal lists of internal links, with no regularity in $U$ required of this test list. We show that its bottom is asymptotically bounded below in probability by
$$
                      \lambda_n=\Lambda_L+\mu_\infty+4c_n-a_n.       \tag{3}
$$
Precisely, for each $\epsilon>0$ the probability that $\mathscr G$ holds and the bottom is below $\lambda_n-\epsilon$ tends to zero.

As in [the uniform local count estimate §3](WILSON_HORIZONTAL_SPECTRUM.md#3-uniform-integrability-of-local-eigenvalue-counts), we have throughout $\mathscr G$
$$
          J_{b,n}(f)\ge c\|q\|^2-C_n(1+A)^{16/7}\|f\|^2 ,
                        \qquad A=\|X\|_{32} .                         \tag{4}
$$
Indeed the extra pairing is bounded by $C_n\|q\| A\|f\|_{32/15}$ by the linear stencil, so the same interpolation and Young estimate applies. On any subsequence extract a further one with the deterministic empirical limits of [the transverse approximation §3](WILSON_TRANSVERSE_APPROXIMATION.md#3-deterministic-consequences-on-selected-samples). On these sequences $A$ stays bounded. Thus unit test fields violating the desired bound along regular samples would have bounded ordinary energy and a further subsequence converging in $L^2$ to a unit $v\in H^1_0$. The limit has zero divergence by [the horizontal compactness proof](WILSON_HORIZONTAL_RECOVERY.md#1-domain-and-comparison), since $b H_U$ is also bounded above by (4) and boundedness of the added term along these fields.

Use the notation $U_b=P(W f)$, $r_b=R f-J U_b$, $V_b=P J^*r_b$ on the lifted lattice from [the form proof §2](WILSON_CORRECTOR_FORM_LIMIT.md#2-orthogonal-decomposition-for-ordinary-differences), with $J$ there the negative sum of shifted diagonal entries. Define $q'=q+U_b+V_b$. Exact horizontality gives $Jq+R f=o(1)$ in norm by the sampled expansion. Since $J V_b=r_b$ and $J U_b=R f-r_b$,
$$
                 Jq'=o(1).
$$
We have $Pq'=q'$, so $\langle q',V_b\rangle=\langle Jq',r_b\rangle=o(1)$. Completing the spatial square yields
$$
 bH_U(f)=\|q'\|^2+
     m^{-4}\sum_x C_x(f_x)-\|U_b\|^2+\|r_b\|^2+o(1)
                 =\|q'\|^2+\mu_\infty+o(1).                           \tag{5}
$$
In the first equality use the penalty-one form, equal to $H_U$ here. In the second use the projection limits (2) in the form proof and the unit norm of $v$.

Write $Y=Y_n(X;f)$. This list tends weakly to zero and has squared norm tending to $a_n$. The mixed term $\langle -U_b-V_b,Y\rangle$ tends to $2c_n$ by [the Gaussian pairing (3)](WILSON_BOCHNER_CELL_SQUARE.md#2-pairing-with-the-horizontal-minimizing-field). Indeed the filtered convergence in [the form proof §3](WILSON_CORRECTOR_FORM_LIMIT.md#3-justifying-the-projections-without-a-low-frequency-assumption) applies to each of these pairings by finite approximation and Cauchy. A fixed finite filter evaluated at the local $f(x)$ has the same convergence as the one with $f$ inside the filter by the translated strong convergence used there. Thus
$$
       J_{b,n}(f)=\|q'+Y\|^2+\mu_\infty+4c_n-a_n+o(1).
$$
Now $q'+Y\rightharpoonup-\nabla v$. Weak lower semicontinuity and the defining quotient for $\Lambda_L$ prove (3) by contradiction along each deterministic subsequence. This proves the probability bound.

## 4. Passing to expectation

On $\mathscr G$, (4) bounds the negative part of the unit bottom by $C_n(1+A)^{16/7}$. This has a bounded moment strictly above two by the 64th moment of $A$. Thus the shortfall below (3), set to zero off $\mathscr G$, tends to zero in $L^2$ of the sample. One can define the bottom as $+\infty$ on the zero subspace. These are measurable finite-dimensional form tests, for example by taking the large-penalty limit for the exact linear equations. By Cauchy and [the norm hypothesis (3)](WILSON_INTEGRATED_BOCHNER.md#2-normalization-and-a-hypothesis-on-concentration), the expected cost of this shortfall times $\|f\|^2$ tends to zero, even though the test list depends on the sample. The missing squared norm off $\mathscr G$ has vanishing expectation and the expected absolute cost there of $bH_U(f)$ is $O(h^8)$ as in the integrated estimate. This proves the lower bound $\lambda_n$ for the last liminf in (2).

Substitution into (2) gives (1), since the constant is $2+12G_4-1/2+\mu_\infty+4c_n-2a_n$. This uses just the finite filters at fixed orders before the indicated limits. No differentiation of an asymptotic equality, interchange of divergent inverse moments, or assertion of joint Gaussian behavior on the growing box is needed.
