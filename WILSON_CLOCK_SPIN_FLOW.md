# Control of the full spin expansion through one discrete Wilson period

29 December 2026 · Analytic proof for review · [Clock](WILSON_BESSEL_CLOCK.md) · [Fusion](WILSON_CLOCK_FUSION.md) · [Gap and constants](WILSON_UNEQUAL_COUPLING_GAP.md)

## 1. A closed scalar test

On a finite spatial three-torus of equal periods $L\ge4$ use the Gauss-invariant space with product Haar and real parameters $b\ge6$, $s\ge0$. Write $M=3L^3$ for both the number of links and the number of squares and
$$
       V=\sum_p\operatorname{Re}U_p,\quad
       K_b=\bigotimes_e K_{b,e},\qquad
       T=e^{sV/2}K_b e^{sV/2}.
$$
The single-link factors are probability convolutions by the Wilson kinetic density. These are the original anisotropic Wilson transfer conventions, with the field-independent constants removed. The temporal and spatial plaquette coefficients are respectively $b,s$. Integrating the temporal links inserts spatial gauge projection, which commutes with both factors. The strictly positive smooth kernel on all spatial links has its unique positive Perron vector in the invariant space by uniqueness and symmetry. All eigenvalues are nonnegative by the character coefficients.

Use $\alpha_b,H_b$ of [the interpolation (1)](WILSON_BESSEL_CLOCK.md#1-the-time-parameter) and define
$$
 \begin{split}
   C_b(x)&=\frac{H_b}6 x^2+\frac5{12b}x^3+
       \frac6{b^2}\big(e^x-1-x-x^2/2-x^3/6\big),\\
   G_b(x)&=\alpha_b x-C_b(x).
 \end{split}                                                       \tag{1}
$$
Here $C_b(x)$ denotes a nonlinear bound, separate from the Casimir $C_n$ of an integer label. Suppose for some $u>0$
$$
 \boxed{\displaystyle
       u>24s,\qquad \alpha_b>C_b'(u),\qquad
                           G_b(u-24s)>2bs .}                        \tag{2}
$$
Then for every transfer level $\lambda$ below the Perron level $\lambda_0$ in the Gauss-invariant space,
$$
 \boxed{\displaystyle
               -\log(\lambda/\lambda_0)
                    \ \ge\ \frac{12}b\,(\alpha_b-C_b'(u)) .}         \tag{3}
$$
A zero eigenvalue has infinite energy. The quantities in (2) are independent of $L$. They cover $[0,s]$ once they hold at $s$ since $G_b$ increases on $[0,u]$.

## 2. The exact equations and the norms

Work with the similar transfer $e^{sV}K_b$. Let $\Psi>0$ be its Perron vector, and define, between successive multiplications by the spatial factor,
$$
       f(t)=\log(K_{1/t}\Psi),\quad 0\le t\le1/b,\qquad
              f(0)=sV+f(1/b)-\log\lambda_0 .                       \tag{4}
$$
The initial convolution is the identity. Constants in $f$ will drop out. For an eigenvector $\Psi_1$ with positive eigenvalue $\lambda<\lambda_0$, use the ratio
$$
       v(t)=\frac{K_{1/t}\Psi_1}{K_{1/t}\Psi},\qquad
                 v(1/b)=(\lambda/\lambda_0)v(0).                   \tag{5}
$$
All these are functions with exact gauge invariance. No spatial symmetry of $\Psi_1$ is required.

Let $L_t$ denote the sum of the one-link generators in [the clock (3)](WILSON_BESSEL_CLOCK.md#2-a-scalar-hitting-time) at coefficient $1/t$. For $t>0$ the equations are
$$
        \dot f=L_t f+N_t(f),\qquad
        \dot v=L_t v+N'_t(f)v .                                    \tag{6}
$$
Indeed $\dot f=e^{-f} L_t e^f$, expressed by summing the rescaled single-link shifts of $e^f$. The linear part is $L_t f$ and in the remaining sum, at each link, one integrates
$e^{\delta_q f}-1-\delta_q f$ and passes to the clock limit. For the ratio differentiate the quotient. The nonlinear addition to $L_t v$ uses $(e^{\delta_q f}-1)\delta_q v$. This gives the stated derivative without assuming a second-order diffusion chain rule.

At fixed volume, the nonzero eigenvectors are smooth by the integral kernel. The functions in (4) and (5) are smooth and continuous in all fixed spatial differentiability norms through $t=0$, since convolution with these central approximate identities commutes with invariant derivatives. The denominators stay positive on compact sets. On interior compact time intervals the same holds for time derivatives. Thus the series below can be differentiated in norm there by ordinary high Sobolev estimates at this fixed volume. Only the resulting bounds have to be uniform in $L$.

Use the [projective vertex norm](WILSON_CLOCK_FUSION.md#2-products-of-displaced-readings) at each labeling, and write $\|h_{\bf n}\|_A$ for its cost. Set
$$
  A_*(h)=\sum_{{\bf n}\ne0}\|h_{\bf n}\|_A,\quad
  S_e(h)=\sum_{\bf n} w_{n_e}\|h_{\bf n}\|_A,\qquad
  W_{\bf n}=\sum_e w_{n_e}.
$$
For the Perron logarithm abbreviate
$$
   R=A_*(f)/M,\qquad S=M^{-1}\sum_e S_e(f),\qquad
           T_2=M^{-1}\sum_{\bf n} W_{\bf n}^2\|f_{\bf n}\|_A .
$$
Uniqueness gives all spatial symmetries for $f$. Permutations and link inversions preserve these costs by unitary identifications and duality, and the axes are interchangeable. Hence **every** $S_e(f)=S$. A gauge-invariant nonconstant labeling has $W_{\bf n}\ge12$. Its support has no degree-one vertex, hence contains a cycle of length at least four, and $w_n\ge3$ for all positive labels.

## 3. Two different bounds on the Perron logarithm

For the upper right derivatives on $0<t<1/b$,
$$
     D^+R\le -\alpha_b S+C_b(S),\qquad
     D^+S\le[-\alpha_b+C_b'(S)] T_2 .                              \tag{7}
$$
In fact the linear part of (6) acts by minus the sum of the rates on the labeling, at least $\alpha_b W_{\bf n}$ in magnitude because $1/t\ge b$. Apply the ordinary upper derivative of a norm to each coefficient vector. All inequalities can also be integrated on compact subintervals by absolute continuity there.

For the nonlinear part in the first inequality, at fixed link $e$ and order $k$ apply [the product estimate (5)](WILSON_CLOCK_FUSION.md#2-products-of-displaced-readings) with its uniform bound $c_k$ at $b$. The cost before dividing by $M$ is at most $c_k S_e(f)^k/k!$. Summing the links and the orders gives $C_b(S)$. For the second inequality, place the output weight on each of the $k$ inputs in turn using subadditivity. At link $e$ the new bound is
$$
   \frac{c_k}{(k-1)!} S^{k-1}
                 \sum_{\bf n} W_{\bf n}w_{n_e}\|f_{\bf n}\|_A .
$$
The sum over $e$ gives the second power of $W_{\bf n}$, which proves (7).

In (4) a square costs $2$ in $A$ and has $W=12$, by the four normalized bivalent tensors in the fundamental representation and the factor $1/2$ in the trace. Consequently
$$
          |S(0)-S(1/b)|\le24s,\qquad |R(0)-R(1/b)|\le 2s .          \tag{8}
$$
Only an upper bound on the norm of the square is needed. The distinction between the normalized costs $R$ and $S$ is important.

## 4. A continuation at fixed volume

At $s=0$ the Perron logarithm is constant. At fixed $L,b$ the value $S(0)$ varies continuously with $s$ on every compact interval. This follows from the isolated simple Perron eigenvalue of the symmetric compact kernel and continuity in $L^2$ of its normalized eigenvector. Applying the smooth integral eigen-equation gives continuity in every fixed differentiability norm, and positivity permits taking the logarithm. The norm series then converge continuously by the fixed-volume bound in §2.

If $S(0)$ reaches $u$ anywhere on the interval of coefficients from zero to $s$, apply (7) at that coefficient $s'$ and (2). Since the second right side is nonpositive up to $u$ and on an open neighborhood of $u$, $S$ cannot increase above $u$ during the kinetic evolution. In fact it is nonincreasing throughout. This also follows starting at time zero by continuity and integrating on interior intervals where the strict coefficient bound holds. Thus throughout the step,
$$
                       u-24s\le u-24s'\le S(t)\le u .
$$
Integrating the **first** inequality of (7), using monotonicity of $G_b$ there and (8), gives
$$
                2s\ge R(0)-R(1/b)\ge G_b(u-24s)/b ,
$$
contrary to (2). It follows that $S(0)<u$ and $S(t)<u$ throughout at the target coefficient. This argument uses the actual periodic Perron logarithm, avoiding a bound on the maximum of each label at possibly different times.

## 5. Excitations

Apply the unweighted calculation to $v$. For a nonlinear term with $k-1$ factors from $f$ and one from $v$, the estimate at $e$ is $c_k S^{k-1}S_e(v)/(k-1)!$. Therefore
$$
       D^+ A_*(v)\le[-\alpha_b+C_b'(S)]\sum_e S_e(v)
                          \le-12(\alpha_b-C_b'(u))A_*(v).
$$
No estimate on a constant term of $v$ is needed. Integrate, use continuity at zero and (5), and cancel $A_*(v(0))>0$ because the eigenvectors are independent. This proves (3). The spatial multiplication drops out of (5) precisely because of the quotient. A bound on the unnormalized excited eigenvalue alone would not yield (3).
