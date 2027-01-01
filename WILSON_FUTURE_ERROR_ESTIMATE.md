# A finite iteration for the weak force error

29 December 2026 · Proof for review · [Identity](WILSON_FUTURE_TEST_IDENTITY.md) · [Coefficients](WILSON_RUNNING_POLYNOMIALS.md) · [Centered price](WILSON_BEYOND_ROOT_PRICE.md)

## 1. Sizes and residuals

Work at $1\le H_*=2^T\le C B^{51/50}$ in a cube of side a sufficiently large fixed multiple of $H_*$. In this note we assume the joined chart with the signed log tests and primitive bound, at present used with $H_*\ge 13\lfloor B^{99/100}\rfloor$. The proof applies with the same input estimates for smaller cubes. Use $\ell=\log(2B)$, $g=1/B$, $r=2^s$, $s\le T$. Choose $\epsilon=1/1000$ in [the truncated force calculation](WILSON_SHORT_GHOST_CYCLES.md#1-statement). In (1) and (2) of [the interpolation calculation](WILSON_FUTURE_TEST_IDENTITY.md#3-integrated-error-equation) use the actual sums $F_s=\sum_{i=1}^4 g^i F_i(s)$ and $f_s=\sum_{i=0}^4 g^i f_i(s)$ of the polynomials, with $g$ now a real number. Set
$$
 \begin{aligned}
  R_s&=\dot F_s-\tfrac12\dot C_s:\nabla^2 F_s+\nabla F_s\,\dot C_s F_s,\\
  R^f_s&=\dot f_s-\tfrac12\dot C_s:\nabla^2 f_s+\nabla f_s\,\dot C_s F_s,\\
  E_s&=F^{\rm ex}(a)-F_s(Y_s),\qquad
            K_s=\nabla F_s(Y_s)\dot C_s,\quad k_s=\nabla f_s(Y_s)\dot C_s .
 \end{aligned}
$$
The polynomial equations cancel all terms of orders through four. By [the force bound (1)](WILSON_RUNNING_FORCE_BOUNDS.md#1-target) and [the price bound (1)](WILSON_RUNNING_PRICE_BOUNDS.md#1-statement-and-first-order) together with the norm rule (5), the remaining terms have estimates
$$
 \begin{aligned}
 N_r(R_s)&\lesssim_\ell
          \sum_{i+j\ge5} g^{i+j} r^{-3+\delta_i+\delta_j},\\
 N_r(R^f_s)&\lesssim_\ell
          \sum_{i+j\ge5} g^{i+j} r^{-4+\gamma_i+\delta_j}
 \end{aligned}                                                       \tag{1}
$$
where $1\le i,j\le4$, $\delta=(0,0,1,2)$, $\gamma=(0,1,1,2)$ on these four indices. Both right sides are $O_\ell(g^5)$. For the first the maximum exponents in $r$ at successive total orders $5,6,7,8$ are $-1,-1,0,1$. For the second they are $-2,-1,-1,0$. Also on $\mathcal B_r$, the bounds for the matrix and row corresponding to $K_s,k_s$ in absolute row sum are $O_\ell(g),O_\ell(1/r)$ respectively. For the matrix use $g+g^2+g^3r+g^4r^2=O(g)$, for the price use $1+g+g^2 r+g^3 r+g^4 r^2=O(1)$.

All these norm bounds apply to the variables evaluated at $Y_s$ in fixed probability moments with an additional factor $C_{p,\eta} B^\eta$ for any fixed $\eta>0$. Maxima over relevant rows are included. Use (6) of the [shell construction](WILSON_SMOOTH_LINK_SHELLS.md#3-an-auxiliary-gaussian-family) and the observation after [the deterministic norm rules](WILSON_RUNNING_POLYNOMIALS.md#2-a-deterministic-norm-for-the-estimates). For a fixed finite product the loss and all logarithms including those from time integrations can together be bounded by $C_{p,\eta}B^\eta$. These arguments use uniform moments for each fixed set of times, with no supremum over realizations of the Gaussian process in continuous time.

At time zero the bound (2) of the truncated force calculation gives
$$
       \|E_0\|_\infty\le C\ell^C
            (B^{-5+6\epsilon}+B^{-2+\epsilon}H_*^{-3})               \tag{2}
$$
on the cutoff, where the norm is over the relevant interior links and colors. For the raw final bound at any intermediate $s$, $\|E_s\|_\infty=O_p(B^\eta)$ for every fixed $\eta>0$. Indeed $F^{\rm ex}$ is bounded by (2) and the finite polynomial at zero time on $a$, and use (1) of the force estimate for the evaluated polynomial at $s$.

## 2. Iteration in the weak equation

Let $w$ be a row of later tests of the allowed polynomial kind at times at least $s$, with absolute row sum $O_p(B^\eta)$ for every fixed $\eta>0$, including all higher fixed moments. Examples are $k_s$ and a fixed number of normalized smoothed test polynomials times such a row. Under the support condition below we obtain
$$
  \boxed{\displaystyle
   \left\|\mathbb E_\mathcal E[w E_s]\right\|_p
        \le C_p B^{1/25}(B^{-5}+B^{-2}H_*^{-3}).}                   \tag{3}
$$
To prove this, use (2) of the interpolation calculation on each component, with its matching test from $w$. The initial term is bounded by the absolute row sum times (2), followed by conditional Jensen and Hölder. The inhomogeneous term uses the row sum times the maximum of $|R_v(Y_v)|$. For the final term, at fixed $v<s$, the **new row** $w K_v$ is a polynomial in tests at times at least $v$. Thus apply the equation again, treating this row as fixed for the next interpolation. Its absolute row sum is at most the old one times the largest absolute row sum of $K_v$. Repeat until six matrices have been used and use the crude bound on $E$ at that time. At the $j$th step, $0\le j<6$, the initial and inhomogeneous terms cost at most
$$
       C_{p,\eta}B^\eta g^j
                 (B^{-5+6\epsilon}+B^{-2+\epsilon}H_*^{-3})
$$
including all time integrations. The remaining term costs at most $C_{p,\eta} B^\eta g^6$. Take $\eta=1/50$ for the total losses above. This proves (3). No small estimate for the absolute moments of $E_s$ at positive time was required.

Take the margin around the initial row larger than eight times the maximal support bound for one force, its Jacobian times an increment, the filters, and the comparison to the compact determinant. All these supports are $O(H_*)$ with absolute constants. Include fixed room for additional tested rows. Thus every insertion is internal, with the full columns of the transverse increments. The exact force need only be evaluated at these interior outputs. It is never differentiated. Uniform estimates conditional on $\mathcal E$ always refer to the ordinary $L^p$ norm of the conditional expectation, allowing exceptional boundary data of small probability.

