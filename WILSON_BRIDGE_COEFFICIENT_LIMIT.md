# The exact limit with two separate endpoint readings

29 December 2026 · Proof for review under [the pair assumptions](WILSON_MIDDLE_CUT_PAIRS.md#1-a-physical-test-with-three-observations) · [Pair translation](WILSON_PAIR_TRANSLATION.md)

## 1. An endpoint restriction

In [the middle-cut test](WILSON_MIDDLE_CUT_PAIRS.md), replace $D_h(v)$ by the following larger number on the same three-time marginal. Allow arbitrary square-integrable functions $a,b$ of one pair, and put
$$
    D_h^{\rm add}(v)=
      \inf\left\{\mathbb E|v_0-a(Z_{-h})-b(Z_h)|^2:
                \ \max(\|a\|_2,\|b\|_2)\le\tfrac12\|v\|_2\right\}.  \tag{1}
$$
All norms are under the actual finite marginal. For any bounded local readings $F$ as in the [middle-cut calculation §2](WILSON_MIDDLE_CUT_PAIRS.md#2-upper-bound-on-the-resampling-cost) with $v=v_F$, the exact ordered limit along an extraction with reflected measure $\nu$ is
$$
         \boxed{\displaystyle
              D_h^{\rm add}(v)\longrightarrow
                       \int\tanh(hE)\,d\nu(E).}                    \tag{2}
$$
The same result holds with any fixed constant in $[1/2,\infty)$ multiplying $\|v\|_2$. The comparison $D_h\le D_h^{\rm add}$ can be strict at positive energy even for a reversible positive transfer.

For the upper bound use $p_N(x)=\tfrac{y}{2}\sum_{j=0}^N((1-y^2)/2)^j$ with $y=x^h$. These polynomials are nonnegative and no larger than $p_*(x)=y/(1+y^2)\le1/2$ on $[0,1]$. Use
$$
     a_N=b_N=\sum_j [x^j]p_N(x)\, v^{(j)},\qquad v^{(j)}=v_{\tau_j F}.
$$
Here $[x^j]$ takes a single coefficient. Their limiting squared norms at fixed $N$ are $\int |p_N(x)|^2 d\nu(E)\le \nu([0,\infty))/4$ by the [cross moments (5)](WILSON_MIDDLE_CUT_PAIRS.md#2-upper-bound-on-the-resampling-cost). Radial clipping in the Hilbert space to the ball in (1) only changes either reading by $o(1)$ in norm. This includes zero limiting mass, since all these norms then go to zero. The earlier polynomial argument gives the upper bound in (2).

## 2. The two normal equations

Keep the unclipped comparisons for the proof of the lower bound. For $Q_t f=\mathbb E[f(Z_t)\mid Z_0]$ let $r_N=v_0-a_N(Z_{-h})-a_N(Z_h)$. The conditional mean of $r_N$ at either endpoint is the same function
$$
              \delta_N=Q_h v-(I+Q_{2h}) a_N .
$$
Indeed stationarity and time reflection on complete spatial cuts identify positive and negative shifts of the pair. For fixed $N$, [the strong translation estimate](WILSON_PAIR_TRANSLATION.md#1-result) on our finite list and the same cross moments show
$$
            \|\delta_N\|^2\ \longrightarrow\
             \int |y-(1+y^2)p_N(x)|^2\,d\nu(E) .
$$
The limit is at most $4^{-N-1}\nu([0,\infty))$. For arbitrary competitors satisfying the bound in (1), drop the nonnegative squared norm of the predictor difference in the expansion about $r_N$. This gives
$$
   \mathbb E|v_0-a(Z_{-h})-b(Z_h)|^2\ \ge\
     \|r_N\|^2-2\|\delta_N\|\big(\|a\|_2+\|b\|_2+2\|a_N\|_2\big).
$$
The last factor has bounded upper limit independent of $N$. First take ordered limits at fixed $N$, then let $N$ increase. The same calculation of $\|r_N\|^2$ as for the upper bound proves (2). In this proof we never invert $I+Q_{2h}$ on the full cut-pair space, where an exact semigroup has not been assumed.

## 3. Consequence and cost of the nonlinear terms

Use the comparison [there in (2)](WILSON_MIDDLE_CUT_PAIRS.md#1-a-physical-test-with-three-observations) with $D_h^{\rm add}$ in place of $D_h$, on **centered** event predictions $v_A-\mathbb E v_A$. The same lower mass (3) follows. Centering avoids any use of translation of the constraint ball by a constant. For real bounded readings use the private-link encoding, after which the centered predictions are exact scalar multiples. Centering removes only mass at zero energy on a subsequence where the means converge. For complex readings add the two real **limiting integrals** in (2) to obtain the required sign. There is no need to split the finite norm constraint into two independent bounds. Thus one can test with two arbitrary competitors with a norm cap on a three-time marginal and a single additional increment if $k>1$.

For the original nonlinear cost, the excess $D_h^{\rm add}-D_h$ is exactly the squared distance of the actual two-endpoint conditional mean from the set of allowed sums in (1), by orthogonality. At $k=1$ and the critical $r=1/2$, the **entire** limiting margin before this excess is
$$
       \int \frac{(1-e^{-2hE})^2}{2(1+e^{-2hE})}\,d\nu(E).
$$
In particular any argument that replaces the true midpoint by an additive two-endpoint regression at leading order must account for a margin quadratic in the low energy. An uncontrolled term linear in the energy can reverse the sign. See [the finite example](WILSON_BRIDGE_HALF_OBSTRUCTION.md).

The mass implication using (1) still needs a strict comparison of the error with the increment. Identity (2) evaluates the error and does not prove this comparison.
