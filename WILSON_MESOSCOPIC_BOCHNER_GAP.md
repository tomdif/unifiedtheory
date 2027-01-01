# A local Bochner estimate at the $\sqrt b$ length

27 December 2026 (New York) · Proof for review · [Integrated cancellation](WILSON_BOCHNER_CANCELLATION.md) · [Proof guide](WILSON_BOCHNER_GUIDE.md)

## 1. The estimate

Let the four-dimensional $SU(2)$ Wilson law have probability density proportional to $e^{-b S_4}$, with $S_4$ the sum of $1-\operatorname{Re}U_p$ once per face. On the product of unit three-spheres let
$$
                \mathscr L=-\Delta_{\rm conf}
                                     +b\,\nabla S_4\cdot\nabla .
$$
Use $b\to\infty$ and $m/\sqrt b\to L\in(0,\infty)$ with each period greater than $400m$. Let $F_b$ be a smooth real gauge-invariant reading with gradient supported on the internal links of a cube of $m$ sites per side. Thus a function of those links alone, invariant under all vertex gauges, is admissible. Write $V_b=\sum_e|\nabla_e F_b|^2$ without site normalization. Assume
$$
        0<\mathbb E V_b,\qquad
               \sup_b\frac{\mathbb E V_b^2}{(\mathbb E V_b)^2}<\infty . \tag{1}
$$
Then
$$
   \boxed{\displaystyle
          \liminf_{b\to\infty}
            \frac{\mathbb E|\mathscr L F_b|^2}{\mathbb E V_b}
                    \ \ge\ \Lambda_L\ \ge\ \frac{4\pi^2}{L^2}.}      \tag{2}
$$
Here $\Lambda_L$ is the first Dirichlet Stokes energy on $(0,L)^4$, the infimum of $\int|\nabla v|^2/\int|v|^2$ on nonzero, divergence-free $H^1_0$ vector lists. The last inequality is just the ordinary scalar Dirichlet estimate in each component. The ratios in (1) and (2) do not depend on a deterministic scaling of $F_b$ or addition of constants.

More generally, take smooth equivariant horizontal fields with the same support at each sample. They may depend on all links in the torus. Use ordinary counting norms and assume (1) for $V_b=\|f_b\|^2$. Then
$$
  \liminf_b \frac{\mathbb E\big[\|\nabla^{\rm conf} f_b\|_{\rm HS}^2
                   +2\|f_b\|^2+b\,\operatorname{Hess} S_4(f_b,f_b)\big]}
                                      {\mathbb E V_b}
                   \ge\Lambda_L .                                    \tag{3}
$$
The metric covariant derivative takes all input links, including external ones. Horizontality means zero gauge divergence in the actual sample, as in [the definitions](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization).

## 2. Proof

Normalize by multiplying $f_b$ by $(m^4/\mathbb E V_b)^{1/2}$ and then use the $m^{-4}$ convention in the estimates below. This makes the denominator one, with bounded fourth moment of the field norm by (1). The ratio in (3) equals the integrated form in [the normalization (1)](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization). The uniform form control in §2 there bounds it below. We can take subsequences attaining the lower limit with a bounded upper value, since otherwise there is nothing to prove. Apply [the combined derivative estimate (1)](WILSON_BOCHNER_CANCELLATION.md#1-setup) at every fixed filter order $n$. By [the scalar cancellation (5)](WILSON_BOCHNER_CELL_SQUARE.md#3-the-scalar-cancellation) the lower bound tends to $\Lambda_L$ as $n\to\infty$. This proves (3). Take $f_b=\nabla F_b$ and use [the integrated Bochner identity (2)](WILSON_INTEGRATED_BOCHNER.md#1-the-operator-and-normalization) to prove (2).

For reference the leading constants in the proof are
$$
 \begin{array}{c|r}
    \text{term}&\text{constant per unit squared norm}\\ \hline
    \text{sampled horizontal Hessian after short variations}
                                             & 3/2-36G_4\\
    \text{ambient Ricci}                       & 2\\
    \text{two gauge derivative identities}    & 12G_4-1/2\\
    \text{transverse derivative and spatial square}
                                             & 24G_4-3\\ \hline
    \text{sum}                                & 0.
 \end{array}
$$
The last row of contributions uses a completed square in the **spatial** differences as well as a dual test in the **configuration** derivatives. These are contributions to a bound. The proof does not assert individual limits for all the terms on arbitrary test fields.

## 3. What it excludes

For a fixed $\epsilon>0$ and fixed upper bound on the ratio in (1), eventually there is no such reading with
$$
         \mathbb E|\mathscr L F_b|^2
                  \le(\Lambda_L-\epsilon)\,\mathbb E V_b .
$$
Equivalently if a sequence violates the target by a fixed positive amount, its normalized gradient fourth moments must diverge along that sequence. Otherwise one could pass to a bounded-moment subsequence.

For example an exact nonconstant eigenfunction of $\mathscr L$ with eigenvalue $\lambda_b$ has this ratio precisely $\lambda_b$, by integration by parts. More generally the ratio is the mean of the spectrum under the energy-weighted spectral measure of the reading. Thus it controls the location of a whole distribution of low dynamical energies only when its higher-energy contribution is also controlled. Taking arbitrary functions and inferring a bound on $\operatorname{Var}(F_b)/\mathbb E V_b$ just from (2) would reverse the information supplied by a spectral mean.

The support and moment restrictions are substantive. In particular evolving a local reading by the full configuration semigroup generally changes its support. The estimate does not prove a Poincaré inequality for the whole Wilson law, and its $L^{-2}$ scale leaves no positive constant at $L\to\infty$. An estimate on a configuration-space generator would also need a comparison to physical time evolution to prove a Yang–Mills mass gap.
