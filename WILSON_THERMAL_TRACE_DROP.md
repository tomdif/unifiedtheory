# A normalized thermal row measures the missing trace

29 December 2026 · Finite Wilson proof for review · [Adjacent rows](WILSON_THERMAL_ROW_RATES.md) · [Finite criterion](WILSON_THERMAL_SCALAR_SEED.md) · [Related stationary row norm](WILSON_THERMAL_ROW_CONCENTRATION.md)

## 1. An estimate using one ordinary circle

Use the ordinary physical transfer $T$ in Perron units, with eigenvalues $1=r_0>r_1\ge\cdots>0$, multiplicities included, and $z_j=\operatorname{Tr}T^j$. At time length $m\ge4$ impose the scalar spectral count of [the adjacent-row theorem](WILSON_THERMAL_ROW_RATES.md#1-a-finite-inequality-with-no-unknown-boundary-law) in a spatial invariant sector $\mathcal S$. Write $r_i^\mathcal S$ for the ordered eigenvalues of $T$ in that sector **including the vacuum at index 0**. The count allows $k-1$ positive scalar exceptions below $\lambda$. With $\ell$ from (1) there, the following holds at this single finite mesh, time period and coefficient:
$$
       \boxed{\displaystyle
           \frac{\ell}{1+\ell}\sum_{i\ge k}(r_i^\mathcal S)^{m-1}
                    \le z_{m-1}-z_m .}                            \tag{1}
$$
The right side uses every electric sector and spatial momentum. When the only restrictions on the path are gauge invariance, time translation, time reflection and the time center flip, all physical transfer states are included on the left. For $k=1$ in this case,
$$
      \boxed{\displaystyle
            z_{m-1}-1\ \ge\ (1+\ell)(z_m-1).}                     \tag{2}
$$
A loss estimate on adjacent cuts thus controls the **excess above one**, even in the presence of many states. No first transfer gap is assumed and the estimate uses the original circle, without waiting for it to become ground-state dominated.

## 2. An ensemble of cut functions

Use the kernel in product Haar coordinates, extended by the gauge projection, and its real physical eigenfunctions $\psi_i$ normalized in Haar $L^2$. Choose the basis adapted to $\mathcal S$. The stationary normalization of the transfer does not mean that the actual ring is stationary in the infinite-time sense. Its one-cut density and two adjacent cut density are
$$
      q(x)=T^m(x,x)/z_m,\qquad p(x,y)=T(x,y)T^{m-1}(y,x)/z_m .
$$
Put
$$
     A=T^{m-1},\qquad a(x)=\sqrt{A(x,x)},\qquad
     v_i(x)=r_i^{(m-1)/2}\psi_i(x)/a(x).
$$
Each component is smooth at this regulator. The vector $v$ has norm one by spectral expansion. The denominator is invariant under all simultaneous spatial symmetries of the transfer, so $v_i$ belongs to $\mathcal S$ whenever $\psi_i$ does. We use positivity twice:
$$
  0\le w(x,y)=\langle v(x),v(y)\rangle=A(x,y)/(a(x)a(y))\le1.
$$
Here the lower bound uses the nonnegative kernel, the upper uses Cauchy–Schwarz. The exact energy of this vector on adjacent cuts obeys
$$
 \begin{aligned}
    z_m\sum_i\mathcal D_m(v_i)
       &=\int T(x,y) A(x,y)(1-w(x,y))\,dx\,dy\\
       &\le \int T(x,y)a(x)a(y)(1-w(x,y))\,dx\,dy\\
       &=\langle a,T a\rangle-z_m
          \le z_{m-1}-z_m .                                      \tag{3}
 \end{aligned}
$$
The difference in the first inequality is the integral of $T(x,y)a(x)a(y)(1-w)^2$. The last bound uses $\|T\|=1$. The choice of power $m-1$ makes the subtracted term exactly $z_m$.

## 3. How much weight the exceptions can take

The Gram matrix of the $v_i$ in the ring law satisfies
$$
           z_m [\langle v_i,v_j\rangle_{q}]_{ij}
                        \preceq \operatorname{diag}(r_i^{m-1}).
                                                                    \tag{4}
$$
Indeed $T^m(x,x)\le A(x,x)$ by the eigenvalues in $[0,1]$, so integrating any linear combination gives (4) by Haar orthogonality. The difference has trace $z_{m-1}-z_m$ from the unit norm of $v$. In particular the missing diagonal weight in **any** subset is bounded by this same quantity.

Take the first $s\ge k$ basis states in $\mathcal S$ and their $v_i$. By (2) of the [adjacent-row theorem](WILSON_THERMAL_ROW_RATES.md), all but a subspace of dimension at most $k$ in their span have the adjacent Dirichlet lower bound. Pull that good subspace back to coefficient space and take an orthonormal basis there completed by at most $k$ orthogonal directions. The sum of the Dirichlet costs over the basis is unchanged. The omitted directions can carry at most $\sum_{0\le i<k}(r_i^\mathcal S)^{m-1}/z_m$ in total squared norm by (4) and the diagonal variational bound. Thus (3) gives
$$
     z_{m-1}-z_m\ \ge\
         \ell\left[\sum_{k\le i<s}(r_i^\mathcal S)^{m-1}
                             -(z_{m-1}-z_m)\right].
$$
Take $s$ to the end of the list. This proves (1) and the algebraic rearrangement (2). All row comparisons were on finite lists. Equations (3)–(4) for the complete family follow by nonnegative summation and the Hilbert–Schmidt formula for powers, or by the continuous positive kernel expansion.

In particular a large scalar gap in a **restricted** spatial symmetry class at a single time period does not give (2) by this proof. In (1) the other sectors may contribute to the right side. The unrestricted spatial version of (2) still uses only the time-zero scalar block.

