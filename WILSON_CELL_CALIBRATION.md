# What happens at the threshold of the 25-region test

29 December 2026 · Controls for review · [Test](WILSON_CELL_RESPONSE.md) · [Implication](WILSON_CELL_PROPAGATION.md)

The strict margin has content even with arbitrary vanishing additive errors. Here is a massless control in the geometry of the **index walk**, followed by a control on the actual link cover.

## 1. The massless scalar on the index lattice

Take a scalar at each $i\in\Lambda$, precision $(1+\epsilon)I-W$ with $W$ the 24-direction walk. Take $\epsilon>0$ on a torus and let it decrease to zero, or use a pinned finite Dirichlet system at zero. Use no auxiliary balls and update each site by its exact one-site conditional expectation. For a test patch $D$ of [the response note](WILSON_CELL_RESPONSE.md#1-exit-times), keep the exterior fixed. The centered interior coordinates $y$ have covariance $B^{-1}$ with
$$
                    B=(1+\epsilon) I-W_D .
$$
Here $W_D$ kills at exit. With the exit profile $p$ of that note, the local generator $A=\sum_{i\in D}p_i Q_i$ has gap at least one conditional on the pins. To see this write $P=\operatorname{diag}(p)$. We have
$$
  y^{\mathsf T}(I-W_D-P^{-1})y
      =\tfrac12\sum_{i,k\in D}(W_D)_{ik}p_i p_k(y_i/p_i-y_k/p_k)^2
      \ge0
$$
by $(I-W_D)p=\mathbf1$. Hence $B\ge (1+\epsilon)P^{-1}$ as $p_i\ge1$. On linear readings in whitened coordinates the generator is $B^{1/2} P B^{1/2}/(1+\epsilon)$, by the one-site residual formula $Q_i y_i=(By)_i/(1+\epsilon)$. The eigenvalues are those of $P^{1/2}B P^{1/2}/(1+\epsilon)$, hence at least one.

For completeness, conditional expectation on a linear Gaussian subspace restricts on homogeneous Hermite degree $m$ to the symmetric tensor power $J_i^{\otimes m}$ of its orthogonal projection $J_i$ on the linear space. This follows by conditional expectation of $\exp(t\cdot z-|t|^2/2)$ for a standard normal $z$ and comparison of coefficients. For $m\ge1$, $I-J_i^{\otimes m}\succeq (I-J_i)\otimes I^{\otimes(m-1)}$ as forms on symmetric tensors. Sum with the positive weights. This proves the same gap on the full centered space. In particular
$$
             V\le\sum_i p_i E_i,\qquad
             J\le\tfrac12\sum_i p_i E_i,\qquad L\le\sum_i p_i E_i .
$$
The constants in the three tests are thus at most $S,S/2,S$, respectively.

They cannot be decreased in the limit. Take $h_0=\sum y_i$. As $\epsilon\downarrow0$,
$$
   E_i(h_0)=1/(1+\epsilon),\qquad
   V(h_0)\to S,\qquad \|(A-1)h_0\|\to0.
$$
Indeed $Ah_0=p^{\mathsf T} B y/(1+\epsilon)$ and the covariance is uniformly bounded on this finite patch. Thus $J(h_0)\to S/2$ and $L(h_0)\to S$. To test any strict improvement, use $h=\sin(t h_0)$ for sufficiently small **fixed** $t>0$. The difference between $h/t$ and $h_0$ in norm is $O(t^2)$ uniformly by the Gaussian sixth moment. The quadratic forms have bounded norms on the patch, and the deficit for the bounded test therefore stays strictly positive. The use of a conditional mean in $y$ is allowed since the exterior collar is observed. This argument applies to mixtures by using just a single entry.

For $n\ge1$ one also has $p_{\min}>1$ since every site has a neighbor inside. At fixed $\epsilon>0$ the same matrix bound gives gap at least $(1+\epsilon p_{\min})/(1+\epsilon)>1$. All three criteria then gain strictly. This checks the transition on the scalar index model. It does not identify that model with the reduction of a massless field on the fine 24-cell cover.

## 2. Product Haar on the original cover

At Wilson coefficient zero, the retained variables have product law. The $T_i$ on the retained variables are commuting projections. Expand a reading in orthogonal components indexed by the subset of coordinates carrying a nonconstant factor. For the terms in $V$, at least one $A_i$ with $i\in D$ meets that subset. On such a component $A$ has eigenvalue $x$ equal to the sum of the corresponding $p_i$, hence $x\ge p_{\min}$. The other components are killed. This gives
$$
      V\le\sum_{i\in D} E_i,\qquad
      J\le\sum_{i\in D}\frac{p_i}{1+p_i} E_i,\qquad
      L\le(2-p_{\min})\sum_{i\in D}p_i E_i.
$$
The middle inequality uses $x/(1+x)=\sum_{i\ {\rm hit}} p_i/(1+x)$. Thus at $n=1$ the first row passes with $K=25$ and $c=848/875$. The second row passes with $K=8/11+15=173/11$. These inequalities apply on every translation and every public mixture.

For positive coupling see [a comparison with local inverses](WILSON_CELL_PARTITION.md). Controlling the response on the refining trajectory remains a separate problem.

[Finite checks](scripts/wilson_cell_response_checks.py) · [Data](data/wilson_cell_response_checks.json) · [Lean](UnifiedTheory/Audit/WilsonCellResponseBounds.lean)
