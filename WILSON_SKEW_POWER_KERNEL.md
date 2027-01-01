# A nearly coincident pair of moduli for a skew kernel

28 December 2026 · Counterexample for review · [Triangle inequality](WILSON_SKEW_TRIANGLE.md) · [Two moduli in the lattice problem](WILSON_REFLECTION_MATRICES.md)

## 1. A circle example

For $0<r<1$ on the probability circle $\mathbb R/(2\pi\mathbb Z)$ use convolution kernels of the difference $x=a-b$, with principal square root,
$$
    g_r(x)=(1-r e^{ix})^{-1/2},\qquad
    \Psi_r(x)=\Re g_r(x),\quad A_r(x)=\Im g_r(x).
$$
The real kernel $A_r$ is skew and $\Psi_r$ is strictly positive pointwise. With $c_j=\binom{2j}{j}/4^j$, the series $g_r(x)=\sum_{j\ge0} c_j r^j e^{ijx}$ has positive coefficients. Thus $\Psi_r$ is positive semidefinite with eigenvalue 1 on constants and $c_j r^j/2$ at both indices $\pm j$, $j\ge1$. The absolute values of the skew eigenvalues coincide with these except for the omitted constant. Consequently
$$
     (A_r^*A_r)^{1/2}=\Psi_r-\mathbf1,\qquad
     \|(A_r^*A_r)^{1/2}-\Psi_r\|_2^2=1,                             \tag{1}
$$
where $\mathbf1$ denotes the constant kernel, the rank-one projection.

Write $1-r e^{ix}=R e^{i\theta}$, $|\theta|<\pi/2$. Then
$$
   (\Psi_r-|A_r|)^2
       = R^{-1}(1-|\sin\theta|)
       \le R^{-1}\cos\theta = \Re(1-r e^{ix})^{-1} .
$$
The final kernel has mean one. Thus the **entrywise** modulus also differs in Hilbert–Schmidt norm by at most one. Yet
$$
   q_r^2=\|\Psi_r\|_2^2=1+\tfrac12\sum_{j\ge1} c_j^2 r^{2j}
                      \ \longrightarrow\ \infty .
$$
For instance $c_1=1/2$ and $c_{j+1}/c_j=(2j+1)/(2j+2)\ge\sqrt{j/(j+1)}$ give $c_j^2\ge1/(4j)$. Divide the two kernels first by $q_r$, then if desired adjust the skew kernel to have unit norm as well since $\|A_r\|_2^2=q_r^2-1$. Both distances tend to zero. The trace of $\Psi_r^3$ stays bounded before normalization, since $c_j^2\le1/(j+1)$ by the same recurrence. Hence the ratio in the triangle bound does tend to zero after normalization.

The ground kernels even have a Gram decomposition using nonnegative vectors. Let $U=\cos^2 \alpha$ with $\alpha$ uniform on $[0,\pi/2]$. Integration by parts gives $\mathbb E U^j=c_j$. For the Poisson kernel $P_q$ of Fourier coefficients $q^{|j|}$ we have
$$
   \Psi_r=\tfrac12\mathbf1+\tfrac12\mathbb E P_{rU},\qquad
   P_{rU}(a-b)=\int P_{\sqrt{rU}}(a-t)P_{\sqrt{rU}}(b-t)\,dt
$$
with probability Haar. These functions are nonnegative by the geometric sum.

## 2. Finite matrices and the limitation

Restrict the same kernels to the uniform $N$-point cyclic group with probability counting measure. They remain skew and positive Gram respectively. At fixed $r<1$ the Hilbert–Schmidt norms and entrywise errors converge by Riemann sums. To check (1) after discretization, Fourier coefficients add over residues modulo $N$. On centered representatives each of the two alias errors in $\ell^1$ is bounded by the corresponding absolute Fourier tail from $|j|\ge (N-1)/2$. The reverse triangle inequality for complex moduli bounds the additional error of taking the operator modulus by the same tail. Thus the discrete squared error in (1) tends to one at fixed $r$. A diagonal choice gives finite-dimensional examples of arbitrarily good relative agreement. A scalar phase $e^{ipz}$ multiplying $A_r$ in an additional wall coordinate $z$ can give a prescribed nontrivial translation character without changing either modulus.

This is a counterexample to a dimension-free separation using the two kernel moduli and positivity of the reference kernel alone. It does **not** construct a Wilson transfer, an odd eigenstate of one, or a refinement with an anomalously small mass. The factor measured in [the ground-state test](WILSON_ODD_REFLECTION_COST.md) needs separate control.

