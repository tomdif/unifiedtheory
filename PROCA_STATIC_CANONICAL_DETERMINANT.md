# Static Proca vacuum energy from a local spatial cochain Hamiltonian

On \(ds_E^2=N(x)^2dt^2+q_{ij}(x)dx^idx^j\), the physical Proca frequencies determine the covariant massive one-form determinant divided by the scalar determinant. On a finite spatial mesh they differ by an explicit, mass-independent measure factor per temporal frequency. A mass contrast whose weights sum to zero cancels it, including its variation under a change of the static lapse or spatial metric.

## Finite regulator at each temporal frequency

Let \(D:V^0\to V^1\), \(C:V^1\to V^2\) be spatial exterior derivatives with \(CD=0\). Denote by \(G_p(w)\) the positive Gram matrix of spatial \(p\)-forms with measure \(w\,dV_q\), including inverse metric contractions. Define
\[
S=G_0(N),\quad F=G_0(1/N),\quad
M=G_1(N),\quad K=G_1(1/N),\quad W=G_2(N).
\]
At temporal frequency \(\omega\), the spacetime exterior derivatives and metrics on degrees \(0,1,2\) are
\[
d_0=\binom{i\omega}{D},\qquad
d_1=\begin{pmatrix}-D&i\omega\\ 0&C\end{pmatrix},\qquad
\mathcal G_0=S,\quad \mathcal G_1=F\oplus M,\quad \mathcal G_2=K\oplus W .
\]
Thus \(d_1d_0=0\) for every real \(\omega\). The adjoints in \(\Delta_0=d_0^*d_0\) and \(\Delta_1=d_0d_0^*+d_1^*d_1\) use these Gram matrices. The symbol \(\dagger\) below denotes an ordinary conjugate transpose.

For \(m>0\), put
\[
B=C^\dagger WC+m^2M,\qquad
A=K^{-1}+m^{-2}DF^{-1}D^\dagger .
\]
The physical Hamiltonian on spatial coordinates \(u\) and canonical momenta \(\pi\) is \((\pi^\dagger A\pi+u^\dagger Bu)/2\). The local Gauss equation eliminates the temporal component, producing the positive momentum-divergence term \((D^\dagger\pi)^\dagger F^{-1}(D^\dagger\pi)/(2m^2)\). Its squared frequencies \(\nu_j^2\) are the eigenvalues of \(AB\), which is similar to the positive matrix \(A^{1/2}BA^{1/2}\).

The exact determinant identity is
\[
\boxed{\displaystyle
\frac{\det(\Delta_1(\omega)+m^2)}{\det(\Delta_0(\omega)+m^2)}
=\frac{\det K}{\det M}\prod_{j=1}^{\dim V^1}(\omega^2+\nu_j^2).}
\]
To prove it, \(d_1d_0=0\) gives
\[
\frac{\det(\Delta_1+m^2)}{\det(\Delta_0+m^2)}
=\frac{\det(d_1^\dagger\mathcal G_2 d_1+m^2\mathcal G_1)}
{(m^2)^{\dim V^0}\det\mathcal G_1}.
\]
This follows by comparing the nonzero spectra of \(d_0d_0^*\) and \(d_0^*d_0\), including their actual ranks. It also holds when \(\omega=0\) and the complex has cohomology. The temporal block of the numerator is \(J=D^\dagger K D+m^2 F\). Its Schur complement on spatial forms is \(B+\omega^2 E\), where
\[
E=K-KD J^{-1}D^\dagger K=A^{-1},\qquad
\det E=\frac{\det K\,(m^2)^{\dim V^0}\det F}{\det J}.
\]
The last formula follows from the matrix determinant lemma and proves the boxed identity. No primed determinants, Gauss-gauge volume or zero-mode exclusions enter the massive problem. For sampled pointwise \(G_1\) with three components per site the contact is \(\log(\det K/\det M)=-6\sum_x\log N(x)\). Using a coordinate Lebesgue determinant in place of the metric determinant would change the contact.

## Vacuum energy and continuum convergence

Take positive mass squares \(s_i\) and weights \(c_i\). When \(\sum c_i=0\), frequency integration at fixed mesh gives
\[
\frac12\int_{\mathbb R}\frac{d\omega}{2\pi}\sum_i c_i
\log\frac{\det(\Delta_1(\omega)+s_i)}{\det(\Delta_0(\omega)+s_i)}
=\frac12\sum_i c_i\sum_j\nu_j(s_i).
\]
Indeed, \(\int d\omega/(2\pi)\log[(\omega^2+u^2)/(\omega^2+v^2)]=u-v\) for \(u,v>0\). On a static thermal circle of length \(\beta\), summing Matsubara frequencies instead gives \(\sum_{i,j}c_i\log[2\sinh(\beta\nu_j(s_i)/2)]\) for the Euclidean effective action.

There is also a continuum theorem on a periodic spatial box. Take \(q,N\) smooth and uniformly positive, a fixed box, and uniformly spaced cubic grids with periodic forward derivatives. Use coordinate components of forms at each cell, the usual antisymmetrized exterior derivative, and sampled pointwise Gram matrices including spatial cell volume. Keep \(\omega\) continuous. If \(\sum c_i=\sum c_i s_i=\sum c_i s_i^2=0\), both sides converge to the filtered covariant static determinant per unit coordinate time. The proof has two steps.

1. **Spectral convergence at fixed \(\omega\).** Identify grid cochains with their trigonometric interpolants using the discrete Plancherel normalization. The flat complex on each Fourier mode has differential given by exterior multiplication by \((i\omega,\kappa_a(k))\), with \(\kappa_{a,j}=(e^{iak_j}-1)/a\). The flat minimal primitive is contraction by its Hermitian dual divided by \(\omega^2+|\kappa_a|^2\), set to zero at the joint zero mode. It converges in operator norm to its continuum counterpart. Each fixed mode converges, and the tail above spatial frequency \(K_0\) has norm at most \(\pi/(2K_0)\), since \(|\kappa_a(k)|\ge 2|k|/\pi\) in the first Brillouin zone. The flat projections onto exact and closed cochains converge strongly by the same modewise formulas. All these grid maps are extended by zero on frequencies outside the grid.

   Sampled Gram operators, extended by the identity outside the grid, converge strongly to multiplication by the corresponding continuum Gram matrix. This holds first on trigonometric polynomials by smooth sampling, then on \(L^2\) by uniform bounds. The same holds for inverses and positive square roots. If \(Z_a\) is a flat orthogonal projection onto a closed or exact subspace, its projection in the Gram metric \(G_a\) is
   \[
   [Z_aG_aZ_a+(1-Z_a)]^{-1} Z_aG_a .
   \]
   These operators and their adjoints converge strongly, with uniformly bounded norms. Compose the flat primitive on the right with the weighted projection onto its exact range and on the left with the complement of the weighted closed domain. This gives the weighted minimal primitive, since all solutions of \(du=y\) differ by a closed cochain. After conjugating by the square roots of the Gram matrices, the resulting compact operators converge in norm. Here multiplication of a fixed compact operator by strongly convergent uniformly bounded factors on its left, or by factors with strongly convergent adjoints on its right, gives norm convergence. Their nonzero singular values give the reciprocals of those of the exterior derivative. Consequently each fixed positive Hodge eigenvalue converges. At \(\omega=0\) harmonic multiplicities are precisely the cohomology of the periodic complex, while for \(\omega\ne0\) this Fourier-time complex is acyclic.

2. **Summable tail.** Uniform upper and lower Gram bounds compare the ordered positive singular values of each exterior derivative with the flat ones by fixed multiplicative constants. This follows from the singular-value minimum–maximum principle, or by writing the weighted operator as \(G_{p+1}^{1/2}d_pG_p^{-1/2}\). The positive spectrum of the \(p\)-form Hodge Laplacian combines the squared positive singular values from degrees \(p-1\) and \(p\). The three cancellations give \(|\sum_i c_i\log(\lambda+s_i)|\le C(1+\lambda)^{-3}\). Thus the high-frequency tail is controlled uniformly by a constant times the tail of
   \[
   \int_{\mathbb R}d\omega\sum_{k\in (2\pi/L)\mathbb Z^3}
          (1+\omega^2+|k|^2)^{-3}<\infty .
   \]
   Fixed-mode convergence and this bound justify the spatial continuum limit. They avoid treating any individual divergent zero-point sum as an observable.

The equality uses a specified common static metric and a positive lapse. It tests the response to arbitrary spatial lapse profiles. It does not compare vacua under changes to a time-dependent foliation or establish emergence of local normal evolution. The usual continuum vector-minus-scalar formula uses compatible metric regularization. A common finite regulator followed by a trace-class contrast fixes the normalization in this calculation. [Buchbinder, de Paula Netto and Shapiro](https://arxiv.org/abs/1703.00526)

The [finite cochain check](scripts/tensor_proca_static_cochains.py) uses a three-dimensional periodic mesh with nonuniform lapse and a nondiagonal spatial metric. It computes the covariant Laplacians from weighted exterior derivatives, the canonical frequencies both from the quadratic Hamiltonian’s symplectic generator and from the positive generalized eigenproblem, and the contact independently. It retains the zero-frequency scalar and four one-form harmonic modes.
