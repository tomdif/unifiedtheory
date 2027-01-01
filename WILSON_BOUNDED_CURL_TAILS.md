# Bounded tests of high-pass curl fluctuations

29 December 2026 · Proposed proof for review · [Weak iteration](WILSON_UNIFORM_JOINT_ITERATION.md) · [Reflection](WILSON_REFLECTED_SHELL_TAILS.md)

Use the setting of [the growing-order estimate](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup), including $t_B=B^\delta$, $S=\exp(t_B)$, $\delta=10^{-5}$, the cutoff $\chi$ and $q=\mathbb P(\chi<1)$. Put $H=2^T$. Suppose on the support of the cutoff the sup norm of the scaled canonical primitive is at most $A\le B^{1/10}$. For two translates $f,f'$ in one orientation with distance at most $C r$, $1\le r=2^t\le H$, define the real row in any one color
$$
               Z(x)=r^2\{(d M_t x)_f-(d M_t x)_{f'}\}.
$$
Allow the required margins for its entire support, including the fixed $O(r)$ displacement and $C(N+1)^2 H$ for iteration. Suppose $A(r/H)^3\le C$. Then for $1\le z\le B^{1/4}$,
$$
 \boxed{\displaystyle
  \mathbb P(\chi=1,\ |Z(a)|\ge z)
       \le C e^{-c z^2}+e^{-t_B^3/2} + e^{C t_B}q .}                \tag{1}
$$
All constants may depend on the fixed geometry. The crucial feature is that the multiplier on $q$ has no $z$ in its exponent.

The coefficient estimates in [the oscillation proof](WILSON_SMOOTHED_OSCILLATION.md#2-coefficient-estimates) are deterministic. At $u=2^s$ they give
$$
 \begin{gathered}
     0\le v_s=Z C_s Z^*\le C,\qquad
     \|Z\dot C_s\|_1\le C D(u,r),\qquad D(u,r)=\min(u^4/r,r^2 u),\\
    \int_0^T D(u,r)u^{-3}\,ds\le C,\qquad
          |Z(M_T a)|\le C A(r/H)^3\quad\text{on the cutoff}.
 \end{gathered}
$$
The independent bridge value $Z(\eta_T)$ is centered Gaussian of variance bounded by $C$.

Set $\alpha=\epsilon z$ for a small absolute $\epsilon>0$ depending on these constants. Use the increasing bounded function
$$
    h(x)=\frac{1}{1+\exp(\alpha(z-x))},\qquad
    h_s(x)=\mathbb E_{G}h(x+\sqrt{v_s}\,G)
$$
with $G$ standard real Gaussian. Then $0\le h_s'\le\alpha h_s$, $h(x)\ge1/2$ for $x\ge z$, and $h(x)\le e^{\alpha(x-z)}$. Set $m(s)=\mathbb E[\chi h_s(Z(Y_s))]$. The identity $\dot h_s=\dot v_s h_s''/2$ cancels the diffusion term in [the interpolation identity](WILSON_JOINT_FUTURE_EQUATION.md#1-the-identity). For fixed $B$ all derivatives of $h$ are bounded. Gaussian differentiation here follows directly by integrating the one-dimensional heat equation or by the Gaussian covariance derivative on smooth functions with bounded derivatives. For the latter, add a fixed independent noise to nonsingularize the covariance, differentiate its density under the integral, integrate by parts twice and pass to zero added variance by domination. This argument also works for the later smooth test in subsequent insertions, with polynomial factors at the earlier times.

Apply (1) of the growing-order estimate to the row $h_s'(Z(Y_s)) Z\dot C_s$ and include the direct cutoff derivative. Its absolute row sum is bounded by $C D(u,r)\alpha h_s(Z(Y_s))$. Hence
$$
       |m'(s)|\le C\alpha D(u,r)
        \left[B^{-1/2}u^{-3}m(s)+e^{-t_B^3}+C L^6q\right].
$$
The multiplier of $m(s)$ integrates to at most $C\alpha B^{-1/2}$, bounded independently of $B,z$. The other factors use $D(u,r)\le H^3$, $T\le C t_B$ and $\log L\le3t_B$. The integrating factor inequality backwards from $T$ yields
$$
                    m(0)\le C m(T)+\tfrac14 e^{-t_B^3/2}
                                                +e^{C t_B}q.
$$
For the terminal bound, $Z(M_T a)$ is bounded by a constant, and the two independent real Gaussian noises contributing to $m(T)$ have total variance at most a constant. Therefore
$$
             m(T)\le\exp(-\alpha z+C\alpha+C\alpha^2)
                                             \le C'e^{-c z^2}
$$
after choosing $\epsilon$ small. Since $v_0=0$, this proves the right tail by the lower bound for $h$ on $[z,\infty)$. Apply it also to $-Z$ to get (1).

This proof never multiplies a cutoff error by a power of the measured curl growing with the size of the box. For every fixed finite list of components and displacements the corresponding Euclidean tail follows by changing constants and taking a finite union.

