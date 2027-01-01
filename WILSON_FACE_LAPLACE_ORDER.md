# A simultaneous Laplace bound for Wilson face prices

27 December 2026 · Proof for review · [Strip operator](WILSON_LONG_STRIPS.md#2-removing-just-the-necessary-gauge-averages) · [Earlier rectangular bound](WILSON_MARKED_RECTANGLES.md) · [Use for unrestricted pins](WILSON_SHORT_CONDITIONAL.md)

## 1. Bound

On any rectangular periodic four-dimensional $SU(2)$ Wilson lattice with each period at least two, let $S_f=1-\operatorname{Re}U_f$ for each positive plaquette. The coefficient is the same $b>0$ on every plaquette. For **arbitrary** real $0\le u_f<1/2$,
$$
 \boxed{\displaystyle
 \mathbb E_b e^{\,b\sum_f u_f S_f}
     \le \prod_f
       \left(\frac{w((1-2u_f)b)}{w(b)}\right)^{1/2}
     \le \prod_f(1-2u_f)^{-3/4}.}                                    \tag{1}
$$
Here $w(s)=\int_{SU(2)} e^{-s(1-\operatorname{Re}U)}dU$. If all marked faces contain a common direction, $0\le u_f<1$ is allowed with bound $\prod_f w((1-u_f)b)/w(b)\le\prod_f(1-u_f)^{-3/2}$. No period must grow with $b$. This includes the uniform bound $\mathbb E_b[b S_f]\le3/2$ and, for any fixed $p$, bounded $p$-th moments of $\sqrt b\,|1-U_f|$.

## 2. Order of a convolution and its use in a trace

Let $C_s$ be convolution on $SU(2)$ with $e^{-s(1-\operatorname{Re}U)}$ relative to probability Haar. Then
$$
       0\preceq C_t\preceq \frac{w(t)}{w(s)} C_s
                                  \qquad (0<t\le s).                 \tag{2}
$$
Here is the one-link calculation. On the representation of dimension $d$, the normalized convolution has scalar $I_d(s)/I_1(s)$. Indeed the class angle density is proportional to $\sin^2 x$ and the character is $\sin(dx)/\sin x$. Integrating by parts the character against the tilt gives $d I_d(s)/s$ before the common prefactor, with $I_n(s)=\pi^{-1}\int_0^\pi e^{s\cos x}\cos(nx)\,dx$. The dimension divides out in the scalar. These scalars determine the convolution by the matrix coefficient basis.

For completeness, expanding the exponentials of $se^{\pm ix}/2$ gives
$I_n(s)=\sum_{k\ge0}(s/2)^{n+2k}/(k!(n+k)!)$. It follows that $I_n'-nI_n/s=I_{n+1}$. Expanding the exponential and integrating the even powers by the beta integral also gives $s^{-n}I_n(s)$ as a positive constant times
$\int_{-1}^1 e^{s t}(1-t^2)^{n-1/2}\,dt$. Thus $I_{n+1}/I_n$ is increasing, since its derivative is a variance. Positivity and multiplication prove (2). Finally $s^{3/2} w(s)$ increases by the change of variables $y=s(1-\operatorname{Re}U)$, since the remaining square root is $\sqrt{2-y/s}$ on $[0,2s]$.

Use a common marked direction as time, of period $q$. At step $j$ let $T_j$ be the symmetric Wilson transfer with coefficient $(1-u_f)b$ on the chosen temporal faces of that step and ordinary spatial half weights. In temporal gauge the middle of this operator is a tensor product of one-link convolutions compressed by vertex gauge averaging. This follows by integrating the time links, which rotate the upper slice at the corresponding vertices. Both the unmodified and modified products commute with the average since each single-link kernel is bi-invariant as a two-endpoint kernel. The positive spatial half weights multiply on both sides. In particular if $T$ is the ordinary transfer, tensoring (2) and compressing gives
$$
            0\preceq T_j\preceq a_j T,\qquad
        a_j=\prod_{f\text{ at }j}w((1-u_f)b)/w(b).
$$
These operators are compact and Hilbert–Schmidt by their bounded kernels. The periodic integral is the trace of the product, including the final closing gauge. The eigenvalue min-max inequality gives $\|T_j\|_{\mathcal S_q}\le a_j\|T\|_{\mathcal S_q}$. Schatten Hölder gives
$$
             \operatorname{Tr}(T_1\cdots T_q)
                       \le \Big(\prod_j a_j\Big)\operatorname{Tr}T^q .
$$
This step permits the marked locations to vary between time steps. It does not require operator monotonicity of taking powers. Dividing by the ordinary trace proves the common-direction claim.

For a general list write the exponential on the left of (1) as the product over four axes of
$$
                \exp\!\left(\tfrac b2\sum_{f\text{ containing the axis}}
                                       u_f S_f\right).
$$
Every face occurs exactly twice. Apply scalar Hölder with four equal exponents and the common-direction result. This proves (1).

## 3. Consequences for the actual stack

The independent draws of each new pin given its parents satisfy for $0\le t<1$
$$
      \mathbb E\left[e^{tb p_h}\mid\text{parents}\right]
              =\frac{w((1-t)b\alpha r(t_h))}{w(b\alpha r(t_h))}
              \le (1-t)^{-3/2}.
$$
The ratio is one at zero pin mean. Consequently one can multiply the bound (1) by $\prod_h(1-t_h')^{-3/2}$ when adding $b\sum_h t'_h p_h$ to the exponent, for any fixed coefficients $0\le t'_h<1$, by integrating from the last observations backwards. This gives another proof of [the primitive estimate](WILSON_UNRESTRICTED_MARKS.md#1-change-of-question).

In particular with the scaled logs $X$ about the canonical lift in [that note](WILSON_UNRESTRICTED_MARKS.md#4-a-local-implication-in-free-coordinates), for every fixed $p\ge1$
$$
        \|\sqrt b\,|1-V_f|\|_p+\|X_e\|_p\le P_p(N),                   \tag{3}
$$
where $P_p$ is polynomial in the spacing ratio $N=2^J$, with no $\log b$ loss. Indeed the deterministic comparisons before the application of thresholds bound the left variables by sums of $\sqrt{b S_f}$ and $\sqrt{b p_h}$ with polynomial absolute coefficient sums. Apply the triangle inequality in $L^p$. The same argument applies to a maximum over a bounded stencil of final links. This controls moments under the actual sampling law and also after averaging any exact conditional draw back over the data that produced it.

