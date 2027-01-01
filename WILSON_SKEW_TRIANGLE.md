# A triangle obstruction to two simultaneous moduli

28 December 2026 · Kernel inequality for review · [Reflection matrices](WILSON_REFLECTION_MATRICES.md) · [Wilson application](WILSON_ODD_REFLECTION_COST.md) · [Limitation](WILSON_SKEW_POWER_KERNEL.md)

## 1. The estimate

Work with complex Hilbert–Schmidt kernels on a common probability space. Write $\|\cdot\|_2$ for Hilbert–Schmidt norm, $\|\cdot\|$ for operator norm. Suppose $\Psi$ is positive semidefinite and has a real nonnegative kernel. Let $A^{\mathsf T}=-A$ be skew under ordinary transposition. Put
$$
 B(a,b)=|A(a,b)|,\qquad C=(A^*A)^{1/2},\qquad
 d=\|B-\Psi\|_2+\|C-\Psi\|_2,\qquad q=\|\Psi\|_2 .
$$
Then for $\Psi\ne0$
$$
 \boxed{\displaystyle
       d\ge(1-1/\sqrt2)
                  \sqrt{\frac{\operatorname{Tr}\Psi^3}{\|\Psi\|}}.}  \tag{1}
$$
The spectral factor under the root is at most $q^2$. It equals $q^2$ whenever the nonzero eigenvalues of $\Psi$ are equal, irrespective of their number.

There is a spatially weighted version. Let $S$ be any real symmetric nonnegative measurable kernel of operator norm at most one, allowing a Hilbert–Schmidt kernel or a bounded integral operator. Put
$$
   w_a(b,c)=\Psi(a,b)\Psi(a,c)S(b,c),\qquad
   M_S=\int\min\{w_a(b,c),w_b(c,a),w_c(a,b)\}\,da\,db\,dc.
$$
Then for $q>0$
$$
                 d\ge M_S/(4q).                                   \tag{2}
$$
For example, if $\Psi$ is block diagonal on disjoint measurable components, take $S$ equal to $\Psi$ divided by its local operator norm on each component, zero on the zero components. The integral is then the sum of the individual ratios in (1) before taking square roots, even for countably many components. Thus (2) can handle many different sizes of leading eigenvalue in different blocks. Only (1) uses the trace of a cube in its statement.

## 2. A phase on a triangle

Write $u_{ab}=A(a,b)/|A(a,b)|$ on its nonzero set, zero elsewhere. Define $V(a,b)=\Psi(a,b)u_{ab}$. We have $\|A-V\|_2\le\|B-\Psi\|_2$ and $\|V\|_2\le q$. For three points set $x=u_{ab},y=u_{bc},z=u_{ca}$. Then
$$
 \sum_{\rm cyc}\Re(\overline{u_{ab}}u_{ac})
    =-\Re(\bar x y+\bar y z+\bar z x)
    =\tfrac12(|x|^2+|y|^2+|z|^2-|x+y+z|^2)\le 3/2.               \tag{3}
$$
The minus sign uses skew symmetry and the bound also works with zero entries or atoms. Every individual deficit $1-\Re(\overline{u_{ab}}u_{ac})$ is nonnegative. Hence
$$
   \operatorname{Tr}[(\Psi^2-V^*V)S]
     =\int w_a(b,c)[1-\Re(\overline{u_{ab}}u_{ac})]\,da\,db\,dc
     \ge M_S/2 .                                                  \tag{4}
$$
Use cyclic averaging and the minimum of the three weights. All integrals are absolutely controlled by $\operatorname{Tr}(\Psi^2 S)\le q^2$. For a nonsquare-integrable $S$ one can truncate the nonnegative kernel by increasing bounded kernels. The truncated operators have norm at most one by domination on absolute values and converge weakly by the integral formula on positive vectors. This suffices against trace-class operators.

For $S=\Psi/\|\Psi\|$ the three weights coincide. Thus (4) yields $\|V\Psi^{1/2}\|_2^2\le\operatorname{Tr}\Psi^3/2$. On the other hand $\|A\Psi^{1/2}\|_2=\|C\Psi^{1/2}\|_2$. The norm difference between $V\Psi^{1/2}$ and $A\Psi^{1/2}$ is at most $\|B-\Psi\|_2\sqrt{\|\Psi\|}$, and that between $C\Psi^{1/2}$ and $\Psi^{3/2}$ is at most $\|C-\Psi\|_2\sqrt{\|\Psi\|}$. This proves (1).

For (2) we may assume $\|A\|_2\le q$. Otherwise scale $A$ down to norm $q$, leaving $V$ unchanged and decreasing each of the two distances by radial projection in Hilbert–Schmidt space. Factor each difference of squares in
$$
     \Psi^2-V^*V=(\Psi^2-C^2)+(A^*A-V^*V).
$$
The trace norm is at most $2q d$ by the product bound on Hilbert–Schmidt operators. This and (4) prove (2).

## 3. A test using the singular values at several scales

Another variant of (1) uses any positive semidefinite kernel $H\ge0$ pointwise in place of $\Psi$. By the triangle inequality
$$
 d\ \ge\
 \left[(1-1/\sqrt2)\sqrt{\operatorname{Tr} H^3/\|H\|}
                 -2\|H-\Psi\|_2\right]_+ .                         \tag{5}
$$
The bracket is set to zero at $H=0$. For example one may optimize over finite-rank nonnegative Gram kernels. The entrywise condition is essential here. Merely clipping the singular values need not preserve it.

The [power-kernel example](WILSON_SKEW_POWER_KERNEL.md) shows one cannot simply replace the factor in (1) by $q$ with any universal positive constant. Additional structure is needed to obtain a uniform estimate in the intended application.

